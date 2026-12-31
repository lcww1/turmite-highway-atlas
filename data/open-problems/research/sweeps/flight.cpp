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
    puts("word,n,record,release,exit,next,low,high,left,right");
    for(n=400;n<=stop;n++){
        int l=id==1?-n:86-n,r=id==1?n:n+20,lim=id==1?l-1:l+1;
        auto a=t;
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
        int low=y,high=y,mn=x,mx=x;
        while(x>=lim && x<=r-2 && y>=-n && y<=n-2){
            low=min(low,y);high=max(high,y);mn=min(mn,x);mx=max(mx,x);
            step();
            need(t-b<=100000000,"duration guard");
        }
        auto c=t;
        bool odd=(n+id)%2;
        need(x==r-1 && d==1 && y==n-(odd?14:16),"first exit");
        readout(odd?"DECBAADCEFEDBBFC":"BECAAADBBBECAACC");
        for(int j=0;j<3;++j)readout("AABDBBCBDDDCAACC");
        readout("A");
        need(x==r+1 && d==0 && y==n+1 && t==c+65,"east end");
        printf("%d,%d,%lld,%lld,%lld,%lld,%d,%d,%d,%d\n",id,n,a,b,c,t,low,high,mn,mx);
        grow(top);
        if(id==2)grow(west);
    }
    need(!fflush(stdout),"output");
}
