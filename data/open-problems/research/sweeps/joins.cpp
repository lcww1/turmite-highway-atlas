// Replay in the normalised frame. Abort at the first wrong departure or exit.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
const int dx[]={0,1,0,-1},dy[]={1,0,-1,0}, M=36500;
int x,y,d,n,id;
long long t;
vector<vector<unsigned char>> grid(2*M);
string w;
void need(bool ok,const char* what){
    if(!ok){
        fprintf(stderr,"%s: word %d row %d at %lld (%d,%d,%d)\n",what,id,n,t,x,y,d);
        exit(2);
    }
}
inline int step(){
    auto& c=grid[y+M][x+M];
    int a=c;
    c=a==20?0:a+1;
    d=(d+(w[a]=='L'?3:1))%4;
    x+=dx[d];y+=dy[d];++t;
    need(abs(x)<M && abs(y)<M,"coordinate guard");
    if(grid[y+M].empty())grid[y+M].resize(2*M);
    return a;
}
void readout(const char* a){
    for(;*a;++a) need(step()==*a-'A',"old colour");
}
void sweep(const string& code){
    readout("AADBBBEC");
    for(char c:code)readout(c=='S'?"AACC":"AABDBBCBDDDC");
    readout("A");
}
void grow(string& code){
    for(char& c:code)c=c=='S'?'T':'S';
    code+='S';
}
int main(int argc,char** argv){
    need(argc==3,"supply word index and last row");
    id=atoi(argv[1]);int stop=atoi(argv[2]);
    need((id==1 || id==2) && stop>=400 && stop<=36000,"arguments");
    d=id==1?0:2;
    w=id==1?"LLRLRRLLLRLLLLLLLLLRL":"LLRLRRLLLRLLLLRRLLLRR";
    string top=id==1?"T":"STTSSSTSSSSTTSTSTSTSTSTSTT";
    for(int j=0;j<(id==1?199:170);++j)top+="TS";
    string west="SSSTTTSTSTTSSS";
    for(int j=0;j<273;++j)west+=j%2?'T':'S';
    grid[M].resize(2*M);
    int lo=0,hi=0;
    while(y<400){
        step(); lo=min(lo,x);hi=max(hi,x);
        need(t<=3000000,"base");
    }
    need(lo==(id==1?-400:-314) && hi==(id==1?400:420),"base width");
    puts("word,n,join,cap,span,clock,tape");
    int expectedX=-187, previous=-57;
    int largest=0, row=0;
    for(n=400;n<=stop;n++){
        int l=id==1?-n:86-n,r=id==1?n:n+20,lim=id==1?l-1:l+1;

        need(x==r && y==n && d==0,"top start");
        sweep(top);
        need(x==l-1 && y==n && d==3,"west landing");
        if(id==2){
            sweep(west);
            need(x==l-1 && y==223-n && d==2,"west end");
        }
        readout("AADBBBE");
        need(id==1?(x==l && y==n-2 && d==2):(x==l+1 && y==224-n && d==1),"release");
        auto b=t;
        int A=r-n, H=n-(id==1?6:4);
        auto cell=[&](int X,int Y){return grid[M+Y].empty()?65:65+grid[M+Y][M+X];};
        int edge=A;
        if(id==1){
            auto intact=[&](int U){
                if(cell(U,H-1)!='I' || cell(U,H)!='F') return false;
                for(int V=H+1;V<=n-2;++V) if(cell(U,V)!='E') return false;
                return true;
            };
            while(edge>lim && intact(edge-1)) --edge;
            need(edge==expectedX && x<edge && edge<A,"moving edge");
            while(x<edge){
                need(x>=lim && y>=-n && y<=n-2,"west box");step();
                need(t-b<=100000000,"duration guard");
            }
            need(x==edge && d==1 && y==H-1+(r-edge)%2,"edge contact");
            for(int V=H+2;V<=n-2;++V) need(cell(edge-(r-edge)%2,V)=='E',"edge roof");
        }
        // Diagnostic only. How far east does the approach stray from the
        // three active rows, measured from the previous western turn?
        int bad=previous+3,old=previous;
        if(id==2){
            need(x<bad && bad<A,"initial width");
            for(int X=bad+1;X<A;X++)
                need(cell(X,H-1)=='I' && cell(X,H)=='F' && cell(X,H+1)=='E' && cell(X,H+2)=='E',"intact");
        }
        while(x<A){
            if(id==2 && x>bad && (y>H+1 || y<H-1))bad=x;
            need(x>=lim && y>=-n && y<=n-2,"west box");step();
            need(t-b<=100000000,"duration guard");
        }
        need(x==A && y==H-1+n%2 && d==1,"first arrival");
        auto start=t;
        int j=A-(n%2?1:2);
        while(j>=lim+4 && cell(j,H)=='G' && cell(j,H-1)=='J' && cell(j-1,H)=='G' && cell(j-1,H-1)=='J') j-=2;
        if(id==2){
            need(j-previous==-1 || j-previous==1 || j-previous==3,"edge increment");
            previous=j;
        }
        need(j>=lim+31 && j+1<A,"join bounds");
        for(int X=j+1;X<A;++X)
            need(cell(X,H-1)=='J' && cell(X,H)=='G' && cell(X,H+1)=='E',"west column");
        string cap="";
        for(int k=-31;k<=1;++k)for(int z=-31;z<=1;++z)cap+=cell(j+k,H+z);
        int width=id==1?30:18;
        for(int X=A;X<=r-width;++X){
            need(cell(X,H-1)=='I' && cell(X,H)=='F',"east pair");
            for(int Y=H+1;Y<=n-2;++Y) need(cell(X,Y)=='E',"east roof");
        }
        string tape;
        bool hit=false,done=false;
        while(x>=lim && x<=r-2 && y>=-n && y<=n-2){
            if(!hit && x==j && y==H-1 && d==3)hit=true;
            if(hit && x==j+1 && y==H && d==1) done=true;
            if(hit && !done){
                need(x>=j-31 && x<=j+1 && y>=H-31 && y<=H+1 && (x<=j || y<H),"cap bounds");
                tape+=65+step();
            }else step();
            need(t-b<=100000000,"duration guard");
        }
        auto c=t;
        if(id==1){
            need(j==edge-(r-edge)%2,"edge join");
            bool shortTurn=tape=="JGFEEH";
            bool middle=tape=="HKKKILLLJGFEEH" || tape=="HLKKIMLLJGFEEH";
            bool longTurn=tape=="HKKKILLLJGGHKHHILIIJJGFEEHJKMJ" || tape=="HLKKIMLLJGGHKHHILIIJJGFEEHJKMJ";
            need((shortTurn && j==edge) || ((middle || longTurn) && j==edge-1),"edge type");
            expectedX=j+int(longTurn);
        }
        need(hit && done,"cap completed");
        need(c-start==6LL*(n-width+1)+10+220-(id==1?24:56)*(n%2)+4LL*(A-j-1)+(long long)tape.size(),"predicted clock");
        bool odd=(n+id)%2;
        need(x==r-1 && d==1 && y==n-(odd?14:16),"first exit");
        readout(odd?"DECBAADCEFEDBBFC":"BECAAADBBBECAACC");
        for(int j=0;j<3;++j)readout("AABDBBCBDDDCAACC");
        readout("A");
        need(x==r+1 && d==0 && y==n+1 && t==c+65,"east end");
        if(id==2 && bad-old>largest){largest=bad-old; row=n;}
        printf("%d,%d,%d,%s,%lld,%lld,%s\n",id,n,j,cap.c_str(),c-start,t,tape.c_str());
        grow(top);
        if(id==2)grow(west);
    }
    if(id==2) fprintf(stderr,"maximum offset (floor 3) %d at row %d\n",largest,row);
    need(!fflush(stdout),"output");
}
