using System;
using System.Diagnostics;
using System.IO.Ports;
using System.Threading;
using System.Windows.Forms;
using System.Drawing;
using System.Drawing.Drawing2D;
using System.Drawing.Text;
using System.Collections.Generic;

namespace DmxMonitor {
class Receiver {
    public string Name;
    public volatile bool Stop, Open, Done;
    public string Error;
    public long Total, Bad, Last;
    public byte[] Frame;
    public static readonly Stopwatch Clock = Stopwatch.StartNew();
    public readonly int FrameSize;
    readonly int MaxStride;
    public Receiver(string name,int slots) {
        if(slots!=8 && slots!=512)throw new ArgumentOutOfRangeException("slots");
        Name=name;
        FrameSize=slots+1;
        MaxStride=FrameSize+3;
    }
    readonly List<byte> pending=new List<byte>();
    // The two-channel firmware always zeros slots 3 through the last slot. Validate this
    // signature before treating a USB idle gap as an end-of-frame marker.
    bool Valid(int start){
        if(start<0 || start+FrameSize>pending.Count || pending[start]!=0)return false;
        for(int i=start+3;i<start+FrameSize;i++)if(pending[i]!=0)return false;
        return true;
    }
    void Publish(int start){
        byte[] f=new byte[FrameSize];
        pending.CopyTo(start,f,0,FrameSize);
        lock(this){Total++;Frame=f;Last=Clock.ElapsedMilliseconds;}
    }
    // The driver may report Break as 0..3 extra NULs. Work backwards
    // from a known end, so a zero warm or cold value stays in its own slot.
    public void Idle(){
        int end=pending.Count;
        if(end<FrameSize || !Valid(end-FrameSize))return;
        for(int size=FrameSize;size<=MaxStride;size++){
            if(end%size!=0)continue;
            bool ok=true;
            for(int pos=0;pos<end;pos+=size){
                if(!Packet(pos,size)){ok=false;break;}
            }
            if(!ok)continue;
            stride=size;
            for(int pos=size;pos<=end;pos+=size)Publish(pos-FrameSize);
            pending.Clear();
            return;
        }
        // Connected mid-frame or lost bytes. Only the last boundary is known.
        lock(this)Bad++;
        Publish(end-FrameSize);
        stride=0;
        pending.Clear();
    }
    int stride;
    bool Packet(int pos,int size){
        int start=pos+size-FrameSize;
        for(int j=pos;j<start;j++)if(pending[j]!=0)return false;
        return Valid(start);
    }
    public void Feed(byte[] data,int n){
        for(int i=0;i<n;i++)pending.Add(data[i]);
        // Keep enough lookahead to verify alignment across USB reads.
        while(pending.Count>=3*MaxStride){
            if(stride!=0 && Packet(0,stride) && Packet(stride,stride)){
                Publish(stride-FrameSize);
                pending.RemoveRange(0,stride);
                continue;
            }
            stride=0;
            // Two consecutive mixed frames uniquely identify their start codes.
            int start=-1;
            for(int j=0;j<=MaxStride && start<0;j++){
                if(pending[j+1]==0 || pending[j+2]==0 || !Valid(j))continue;
                for(int size=FrameSize;size<=MaxStride;size++){
                    int next=j+size;
                    if(pending[next+1]!=0 && pending[next+2]!=0 && Valid(next)){
                        stride=size;
                        start=j;
                        break;
                    }
                }
            }
            if(start<0){
                if(pending.Count<8*MaxStride)break;
                pending.RemoveRange(0,pending.Count-2*MaxStride);
                lock(this)Bad++;
                break;
            }
            Publish(start);
            pending.RemoveRange(0,start+FrameSize);
        }
    }
    public void Run(){
        try{
            using(var p=new SerialPort(Name,250000,Parity.None,8,StopBits.Two)){
                p.Handshake=Handshake.None;
                p.DiscardNull=false;
                p.ReadTimeout=4;
                p.ReadBufferSize=16384;
                p.Open();
                Open=true;
                byte[] chunk=new byte[2048];
                long check=Clock.ElapsedMilliseconds;
                while(!Stop){
                    // 513 slots at 250k 8N2 take 22.572 ms of the 30 ms period.
                    try{
                        int n=p.Read(chunk,0,chunk.Length);
                        if(n==0) throw new System.IO.IOException("串口已关闭");
                        Feed(chunk,n);
                    }catch(TimeoutException){
                        Idle();
                    }
                    if(Clock.ElapsedMilliseconds-check>1500){
                        check=Clock.ElapsedMilliseconds;
                        if(Array.IndexOf(SerialPort.GetPortNames(),Name)<0)
                            throw new System.IO.IOException("设备已拔出");
                    }
                }
            }
        }catch(Exception e){ Error=e.Message; }
        finally{ Done=true; }
    }
}

class MonitorForm : Form {
    static Color C(int rgb){return Color.FromArgb(255,Color.FromArgb(rgb));}
    static readonly Color Ink=C(0xeef4ff), Dim=C(0x9eafc5), Mint=C(0x64e3c0),
        Warm=C(0xffb46b), Cold=C(0x92c8ff), Card=C(0x161f2d), Track=C(0x2a374b);
    const int ColdSlot=1, WarmSlot=2;
    ComboBox ports=new ComboBox(), length=new ComboBox();
    int Slots { get {return length.SelectedIndex==1?512:8;} }
    Button refresh,link,demo;
    TextBox hex=new TextBox();
    List<Control> manual=new List<Control>();
    System.Windows.Forms.Timer tick=new System.Windows.Forms.Timer();
    Receiver rx;
    byte[] frame;
    int x=48,z=204,drag=-1,fps;
    long total,bad,since,prev,rateAt;
    bool auto;
    string note="请选择 USB 转 RS485 对应的 COM 口", state="离线模拟";
    long Now {get{return Receiver.Clock.ElapsedMilliseconds;}}
    float scale=1,ox,oy;
    Dictionary<Control,Rectangle> layout=new Dictionary<Control,Rectangle>();
    Font ui;

    void Place(Control c,int left,int top,int width,int height,bool local){
        layout.Add(c,new Rectangle(left,top,width,height));
        Controls.Add(c);
        if(local)manual.Add(c);
    }
    Button Btn(string text,int left,int top,int width,Action action,bool local){
        Button b=new Button();
        b.FlatStyle=FlatStyle.Flat;b.FlatAppearance.BorderSize=0;
        b.BackColor=Track;b.ForeColor=Ink;b.Text=text;b.Cursor=Cursors.Hand;
        b.Click+=delegate{action();};
        Place(b,left,top,width,34,local);return b;
    }
    void Fit(){
        if(layout==null || layout.Count==0 || ClientSize.Width==0 || ClientSize.Height==0)return;
        scale=Math.Min(ClientSize.Width/1000f,ClientSize.Height/716f);
        ox=(ClientSize.Width-1000*scale)/2;oy=(ClientSize.Height-716*scale)/2;
        Font old=ui;
        ui=new Font("Microsoft YaHei UI",Math.Max(10,14*scale),GraphicsUnit.Pixel);
        foreach(var pair in layout){
            Rectangle r=pair.Value;
            pair.Key.Font=ui;
            pair.Key.SetBounds((int)(ox+r.X*scale),(int)(oy+r.Y*scale),(int)(r.Width*scale),(int)(r.Height*scale));
        }
        if(old!=null)old.Dispose();
    }
    public MonitorForm(){
        Text="DMX512 灯光监视器 V2  ·  CH1 冷光 / CH2 暖光";
        DoubleBuffered=true;ResizeRedraw=true;AutoScaleMode=AutoScaleMode.None;
        StartPosition=FormStartPosition.CenterScreen;
        BackColor=C(0x0b111b);
        MinimumSize=new Size(820,630);
        var area=Screen.PrimaryScreen.WorkingArea;
        float factor=Math.Min(1.15f,Math.Min((area.Width-40)/1000f,(area.Height-65)/716f));
        ClientSize=new Size((int)(1000*factor),(int)(716*factor));
        ports.DropDownStyle=ComboBoxStyle.DropDownList;
        ports.BackColor=Color.White;ports.ForeColor=BackColor;ports.FlatStyle=FlatStyle.Standard;
        length.DropDownStyle=ComboBoxStyle.DropDownList;
        length.Items.AddRange(new object[]{"8 通道","512 通道"});
        length.SelectedIndex=0;
        length.SelectedIndexChanged+=delegate {Manual();};
        Place(length,262,28,103,32,false);
        Place(ports,425,28,190,32,false);
        refresh=Btn("刷新",625,24,75,Scan,false);
        link=Btn("连接串口",710,24,124,Connect,false);
        link.BackColor=Mint;link.ForeColor=BackColor;
        demo=Btn("自动演示",854,24,118,delegate{
            auto=!auto;since=Now;demo.Text=auto?"暂停演示":"自动演示";Mix();
        },true);
        Btn("纯暖",540,356,96,delegate{Preset(0);},true);
        Btn("中性",646,356,96,delegate{Preset(128);},true);
        Btn("纯冷",752,356,96,delegate{Preset(255);},true);
        Btn("关灯",858,356,96,delegate{z=0;Manual();},true);
        hex.Text="00 80 FF 00 00 00 00 00 00";hex.BackColor=Track;hex.ForeColor=Ink;
        hex.BorderStyle=BorderStyle.FixedSingle;
        Place(hex,135,653,328,30,true);
        Btn("解析预览",476,648,104,Parse,true);
        Resize+=delegate{Fit();};
        Fit(); Scan();Mix();
        tick.Interval=30;tick.Tick+=delegate{UpdateState();};tick.Start();
        FormClosing+=delegate{tick.Stop();if(rx!=null)rx.Stop=true;};
        FormClosed+=delegate{tick.Dispose();if(ui!=null)ui.Dispose();};
    }
    void Scan(){
        string selected=ports.Text;
        ports.Items.Clear();
        try{
            string[] names=SerialPort.GetPortNames();
            Array.Sort(names);
            ports.Items.AddRange(names);
            if(ports.Items.Contains(selected))ports.SelectedItem=selected;
            else if(names.Length==1)ports.SelectedIndex=0;
            else {
                ports.Items.Insert(0,names.Length==0?"未检测到串口":"选择 COM 口");
                ports.SelectedIndex=0;
            }
            note=names.Length==0?"没有发现串口，请插入转接器后刷新":"请选择 USB 转 RS485 对应的 COM 口";
        }catch(Exception e){note=e.Message;}
        link.Enabled=ports.Items.Count>0 && ports.Text!="未检测到串口";Invalidate();
    }
    void Connect(){
        if(rx!=null){rx.Stop=true;link.Enabled=false;note="正在断开…";Invalidate();return;}
        if(ports.SelectedIndex<0 || !ports.Text.StartsWith("COM",StringComparison.OrdinalIgnoreCase)){ports.DroppedDown=true;return;}
        EndDemo();
        foreach(Control c in manual)c.Enabled=false;
        ports.Enabled=refresh.Enabled=length.Enabled=false;
        link.Text="断开串口";
        rx=new Receiver(ports.Text,Slots);frame=null;drag=-1;
        total=prev=bad=fps=0;rateAt=Now;
        note=rx.Name+"  ·  250000 baud  /  8N2";state="正在连接";
        Thread worker=new Thread(rx.Run);worker.IsBackground=true;worker.Start();
        Invalidate();
    }
    void UpdateState(){
        if(rx==null){
            if(auto){
                double a=(Now-since)*Math.PI/5000;
                x=(int)Math.Round(127.5*(1-Math.Cos(a)));z=(int)Math.Round(156+99*Math.Sin(2*a));Mix();
            }
            return;
        }
        if(rx.Done){
            bool failed=!rx.Stop;
            string err=rx.Error;
            rx=null;link.Text="连接串口";ports.Enabled=refresh.Enabled=length.Enabled=true;
            foreach(Control c in manual)c.Enabled=true;
            Scan();note=failed?"串口连接失败或中断，已返回模拟模式":"串口已断开，已返回模拟模式";
            Mix();
            if(failed)MessageBox.Show(this,err,"串口错误",MessageBoxButtons.OK,MessageBoxIcon.Warning);
            return;
        }
        if(!rx.Open || rx.Stop)return;
        lock(rx){
            total=rx.Total;bad=rx.Bad;
            frame=Now-rx.Last>1000?null:rx.Frame;
        }
        if(Now-rateAt>=1000){
            fps=(int)Math.Round(1000.0*(total-prev)/(Now-rateAt));
            prev=total;rateAt=Now;
        }
        state=frame!=null?"实时接收":total==0?"等待有效帧":"信号丢失";
        if(frame!=null)Estimate();
        Invalidate();
    }
    static public byte[] MixValues(int t,int v,int slots){
        byte[] f=new byte[slots+1];
        f[ColdSlot]=(byte)(t<=128?(v*t+64)/128:v);
        f[WarmSlot]=(byte)(t<=128?v:(v*(255-t)+63)/127);
        return f;
    }
    void Mix(){
        state=auto?"自动演示":"离线模拟";frame=MixValues(x,z,Slots);Invalidate();
    }
    void EndDemo(){auto=false;demo.Text="自动演示";}
    void Manual(){EndDemo();Mix();}
    void Preset(int t){x=t;if(z==0)z=204;Manual();}
    void Estimate(){
        int w=frame[WarmSlot],c=frame[ColdSlot];z=Math.Max(w,c);
        x=z==0?128:w>=c?(128*c+w/2)/w:255-(127*w+c/2)/c;
    }
    void Parse(){
        string raw=System.Text.RegularExpressions.Regex.Replace(hex.Text,@"\s+","");
        if(!System.Text.RegularExpressions.Regex.IsMatch(raw,"^00(?:[0-9A-Fa-f]{16}|[0-9A-Fa-f]{1024})$")){
            MessageBox.Show(this,"请输入 00 起始码和 8 或 512 个十六进制通道值。");return;
        }
        EndDemo();frame=new byte[raw.Length/2];
        for(int i=0;i<raw.Length/2;i++)frame[i]=Convert.ToByte(raw.Substring(i*2,2),16);
        Estimate();state="手动帧";Invalidate();
    }
    protected override void OnMouseDown(MouseEventArgs e){
        base.OnMouseDown(e);
        if(rx!=null || e.Button!=MouseButtons.Left)return;
        float u=(e.X-ox)/scale,v=(e.Y-oy)/scale;
        if(u<527 || u>967)return;
        drag=Math.Abs(v-224)<21?0:Math.Abs(v-311)<21?1:-1;
        if(drag>=0){Capture=true;Slide(u);}
    }
    protected override void OnMouseMove(MouseEventArgs e){
        base.OnMouseMove(e);
        if(drag>=0 && Capture && rx==null)Slide((e.X-ox)/scale);
    }
    protected override void OnMouseCaptureChanged(EventArgs e){base.OnMouseCaptureChanged(e);if(!Capture)drag=-1;}
    protected override void OnMouseUp(MouseEventArgs e){base.OnMouseUp(e);drag=-1;Capture=false;}
    void Slide(float u){
        int n=Math.Max(0,Math.Min(255,(int)Math.Round((u-540)*255/414)));
        if(drag==0)x=n;else z=n;
        Manual();
    }
    static void Label(Graphics g,string text,float left,float top,float size,Color color,bool bold=false){
        using(var f=new Font("Microsoft YaHei UI",size,bold?FontStyle.Bold:FontStyle.Regular,GraphicsUnit.Pixel))
        using(var b=new SolidBrush(color))g.DrawString(text,f,b,left,top);
    }
    static void Box(Graphics g,Color color,float left,float top,float w,float h,float r=10){
        if(w<=0)return;
        float d=Math.Min(Math.Min(w,h),r*2);
        using(var p=new GraphicsPath())
        using(var b=new SolidBrush(color)){
            p.AddArc(left,top,d,d,180,90);p.AddArc(left+w-d,top,d,d,270,90);
            p.AddArc(left+w-d,top+h-d,d,d,0,90);p.AddArc(left,top+h-d,d,d,90,90);
            p.CloseFigure();g.FillPath(b,p);
        }
    }
    static void Lamp(Graphics g,int w,int c){
        int v=Math.Max(w,c);
        float k=(float)c/Math.Max(1,w+c);
        Color hue=Color.FromArgb((int)(255-115*k),(int)(147+66*k),(int)(54+201*k));
        using(var p=new GraphicsPath()){
            p.AddEllipse(35,113,456,360);
            using(var glow=new PathGradientBrush(p)){
                glow.CenterColor=Color.FromArgb(v*3/4,hue);
                glow.SurroundColors=new[]{Color.FromArgb(0,hue)};
                g.FillPath(glow,p);
            }
        }
        using(var p=new GraphicsPath()){
            p.AddBezier(224,216,222,246,175,257,175,313);
            p.AddArc(175,225,176,176,180,-180);
            p.AddBezier(351,313,351,257,304,246,302,216);
            p.CloseFigure();
            using(var b=new SolidBrush(C(0x323d4a)))g.FillPath(b,p);
            using(var b=new SolidBrush(Color.FromArgb(v,hue)))g.FillPath(b,p);
            using(var b=new PathGradientBrush(p)){
                b.CenterPoint=new PointF(263,310);
                b.CenterColor=Color.FromArgb(v*4/5,Color.White);
                b.SurroundColors=new[]{Color.FromArgb(0,Color.White)};
                g.FillPath(b,p);
            }
            using(var pen=new Pen(Color.FromArgb(125,Color.White),2))g.DrawPath(pen,p);
        }
        using(var pen=new Pen(Color.FromArgb(95,Color.White),7))g.DrawBezier(pen,193,310,194,295,202,283,212,272);
        Box(g,C(0x080e17),259,110,8,64,2);
        Box(g,Track,245,154,36,26);
        using(var metal=new LinearGradientBrush(new Rectangle(220,169,86,56),C(0x606d7d),C(0x10131c),0f))
            g.FillRectangle(metal,220,169,86,56);
        for(int i=0;i<3;i++)Box(g,C(0x161d27),219,207+i*7,88,3);
    }
    void Slider(Graphics g,int y,string name,int value,Color a,Color b){
        Label(g,name,538,y-43,15,Ink,true);
        Label(g,frame==null?"—":value.ToString(),914,y-45,18,Ink,true);
        using(var brush=new LinearGradientBrush(new Rectangle(540,y,414,8),a,b,0f))
            g.FillRectangle(brush,540,y-4,414,8);
        if(frame!=null){
            int pos=540+414*value/255;
            g.FillEllipse(Brushes.White,pos-9,y-9,18,18);
            using(var pen=new Pen(Track,2))g.DrawEllipse(pen,pos-9,y-9,18,18);
        }
    }
    protected override void OnPaint(PaintEventArgs e){
        base.OnPaint(e);
        Graphics g=e.Graphics;
        g.SmoothingMode=SmoothingMode.AntiAlias;g.TextRenderingHint=TextRenderingHint.AntiAliasGridFit;
        g.TranslateTransform(ox,oy);g.ScaleTransform(scale,scale);
        Label(g,"DMX",24,18,27,Mint,true);Label(g,"灯光监视器",99,20,24,Ink,true);
        Label(g,"串口",375,29,15,Dim);
        Label(g,state,26,72,15,frame==null?Warm:Mint,true);
        Label(g,note,145,72,14,Dim);
        if(rx!=null)Label(g,String.Format("{0} 帧/秒     累计 {1} 帧     异常 {2} 批",fps,total,bad),651,72,14,Dim);
        int w=frame==null?0:frame[WarmSlot],c=frame==null?0:frame[ColdSlot];
        Box(g,C(0x121b29),26,110,474,400,16);
        Lamp(g,w,c);
        Label(g,"灯泡预览",46,130,17,Ink,true);
        Label(g,frame==null?"无信号":w+c==0?"已关灯":w==c?"中性光":w>c?"暖光":"冷光",409,130,15,w==c?Dim:w>c?Warm:Cold);
        Label(g,"相对亮度",103,431,14,Dim);Label(g,"冷光占比",342,431,14,Dim);
        Label(g,frame==null?"—":Math.Round(Math.Max(w,c)*100.0/255)+"%",101,454,24,Ink,true);
        Label(g,w+c==0?"—":Math.Round(100.0*c/(w+c))+"%",340,454,24,Ink,true);
        Box(g,Card,516,110,458,400,16);
        Label(g,rx!=null?"接收值反推  /  只读":state=="手动帧"?"手动帧  /  估算":"滑块模拟",537,130,17,Ink,true);
        Slider(g,224,"R   ·   色温   /   PA0",x,Warm,Cold);
        Slider(g,311,"G   ·   亮度   /   PA1",z,Track,Color.White);
        for(int i=1;i<=2;i++){
            Color hue=i==ColdSlot?Cold:Warm;
            int y=389+i*39,v=i==ColdSlot?c:w;
            Label(g,i==ColdSlot?"CH 1    冷光":"CH 2    暖光",538,y-12,15,hue,true);
            Box(g,Track,654,y-4,239,8);Box(g,hue,654,y-4,239*v/255f,8);
            Label(g,frame==null?"—":v.ToString(),913,y-14,18,hue,true);
        }
        Box(g,Card,26,526,948,106,14);
        for(int i=0;i<9;i++){
            int left=45+103*i;
            Color hue=i==0?Mint:i==ColdSlot?Cold:i==WarmSlot?Warm:Dim;
            Box(g,C(0x101824),left,540,86,78);
            Label(g,i==0?"起始码":"CH "+i,left+19,548,14,hue);
            Label(g,frame==null?"—":frame[i].ToString("X2"),left+23,573,23,hue,true);
        }
        Label(g,"手动帧 HEX",26,653,15,Dim);
        int slots=frame==null?Slots:frame.Length-1;
        Label(g,slots+" 通道  ·  显示前 8 路  ·  250000  8N2  ·  30 ms",616,655,14,Dim);
    }
    [STAThread] public static void Main(){
        Application.EnableVisualStyles();
        Application.SetCompatibleTextRenderingDefault(false);
        Application.Run(new MonitorForm());
    }
}
}
