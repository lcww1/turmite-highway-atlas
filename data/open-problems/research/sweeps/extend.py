"""Generate two finite insertion checks from P and Q, or print their inputs."""
from pathlib import Path
import sys
from switch import profile, need

here = Path(__file__).resolve().parent
if len(sys.argv)==3:
    p,mode = sys.argv[1:]
    need(mode in ("P","Q"),mode)
    print(*profile(int(p),mode),sep="\n")
    sys.exit(0)
code=(here/"epoch.cpp").read_text()


def edit(start,end,text):
    global code
    i = code.index(start)
    j = code.index(end,i)
    code = code[:i]+text+code[j:]


edit("int main(", "    const int dx", r"""
int cuts[5], counts[3];
vector<int> crossing[5];
inline void observe(int x,int dir){
    if(dir%2==0)return;
    int cut=x+(dir==1);
    if(cut<cuts[0] || cut>cuts[4])return;
    for(int k=0;k<5;k++)
        if(cut==cuts[k])crossing[k].push_back(4*d+dir);
}

int main(int argc,char**argv){
    need(argc==3,"supply p P|Q");
    p=atoi(argv[1]);
    need(p==6144 || p==49152,"reference");
    bool mixed=string(argv[2])=="Q";
    need(mixed || string(argv[2])=="P","mode");
    off=mixed?p:0;limit=p/4-48;
    cuts[0]=p/4-16;cuts[1]=p/4+24;cuts[2]=cuts[1]+2;
    cuts[3]=mixed?3*p/4:p/2+48;cuts[4]=cuts[3]+2;
    i=off+(mixed?2:0);W=p+21+i-off;
    cols=p+limit+32;rows=limit+20;
    grid.assign(rows,string(cols,'A'));
    for(int z=2;z<=(mixed?15:13);z++){
        string s;cin>>s;
        need(int(s.size())==W,"input");
        for(int x=0;x<W;x++)at(x,z)=s[x];
    }
""")
code=code.replace("x-i+2*p+2","x-i+off+limit+2").replace("int p,i","int off,limit,p,i")
edit("    long long mid=", "        char type=", """
    long long clock=0,prev=0,minlead=100000000;
    for(;i<off+limit;){
        int r=i-off;
""")
code = code.replace("d<=i+13","d<=r+13").replace("deepest,d-i","deepest,d-r")
edit("        while(u<W){", "            need(u>=-1", """
        long long first=-1;
        while(u<W){
            if(u==W-1 && first<0)first=work;
""")
edit("            u+=dx[dir];d+=dz", "            u+=dx[dir];d+=dz","            observe(u-r,dir);\n")
edit("        cap(type);","        cap(type);", """
        need(first>=0 && work==first+2,"last pair");
        minlead=min(minlead,first-start);
        need(W-r-4>cuts[4],"cap separation");
        for(int j=0;j<3;j++){
            int k=j+(j==2);
            need(!crossing[k].empty() && crossing[k]==crossing[k+1],"crossings");
            counts[j]+=crossing[k].size();
        }
        for(auto& v:crossing)v.clear();
        prev=clock;
""")
edit("        if(argc==3)","        if(type!=","")
code=code.replace("        if(i==p)mid=work;","")
print(code[:code.index('    need(W==2*p')]+"""
    cout<<minlead<<" "<<p<<" "<<argv[2]<<" "<<limit<<" "<<counts[0]<<" "<<counts[1]<<" "<<counts[2]
        <<" "<<maxdepth<<" "<<deepest<<" "<<prev<<" "<<clock<<endl;
}
""")
