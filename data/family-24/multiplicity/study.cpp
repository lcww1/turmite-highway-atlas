// Scan all two-block candidates at right indices 0..limit, inclusive, or stop at a certified highway.
// Each left run follows a four-corner square up to its first right.
// Cells hold literal colours. A boundary stop is reported, never wrapped.
#include <algorithm>
#include <map>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
using I=int64_t;
constexpr int W=8192, R=W/2, O=R*W+R;
constexpr int D[]={W,1,-W,-1};
void need(bool a){if(!a)throw runtime_error("invalid scan");}
struct Result {
    int score=0,a=-1,b=-1,c=-1;
    I right=-1,start=-1;
};
struct Walker {
    vector<uint16_t> grid;
    int g[128]={};
    I t[128]={};
    Walker():grid(size_t(W)*W){}
    Result compare(int n,I idx) {
        Result out;
        out.right=idx;out.start=t[idx&127];
        auto gap=[&](int i){return g[(idx+i)&127];};
        int m=n-2,a=gap(10)/4-2,b=gap(14)/4-1,c=gap(22)/4;
        for(int block=0;block<2;block++){
            int pattern[]={0,0,1,2,8,4,4*(m-1),4*(m-1),2,4*(a+2),4*a+2,2,8,
                4*(b+1),4*b,4*(m-1),1,8,2,1,4*m,4*c,4*c,1,4*(m-1)+2,4*(m-1),0,1,4*m};
            for(int j=1;j<=29;j++){
                if(gap(block*29+j)!=pattern[j-1])return out;
                if(j==10&&(a<0||a>n-5))return out;
                if(j==14&&(b<0||b>n-4))return out;
                if(j==22&&(c<0||c>n-2))return out;
                if(!block&&j==10)out.a=a;
                if(!block&&j==14)out.b=b;
                if(!block&&j==22)out.c=c;
                out.score++;
            }
            a=n-5-a;b=n-4-b;c=n-2-c;
        }
        return out;
    }
    // Try periods suggested by recent right gaps. A period is accepted only
    // by a complete literal cycle and an exact translated-ray comparison.
    struct Proof { int period=0,dx=0,dy=0,rights=0,checks=0; };
    Proof prove(const string& w,int u,int h,I r){
        if(r<128)return {};
        for(int j=1;j<=64;j++){
            bool repeated=true;
            for(int a=0;a<j;a++)if(g[(r-a)&127]!=g[(r-j-a)&127]){repeated=false;break;}
            if(!repeated)continue;
            int p=int(t[r&127]-t[(r-j)&127]);
            int pos=u,dir=h,rc=0;
            string dirs;
            map<int,uint16_t> after;
            bool fits=true;
            for(int i=0;i<p;i++){
                if(pos<W||pos>=W*(W-1)||pos%W==0||pos%W==W-1){fits=false;break;}
                auto &c=after.emplace(pos,grid[pos]).first->second;
                bool b=w[c]=='R';
                dir=(dir+(b?1:3))&3;
                dirs+=char('0'+dir);
                rc+=b;c=(c+1)%w.size();pos+=D[dir];
            }
            int dx=pos%W-u%W,dy=pos/W-u/W;
            if(!fits||rc!=j||(!dx&&!dy)||dir!=h||(dirs+dirs).find(dirs,1)!=size_t(p))continue;
            int checks=0;
            for(auto [k,_]:after){
                int x=k%W,y=k/W;
                while(unsigned(x)<W&&unsigned(y)<W){
                    int before=grid[y*W+x];
                    x+=dx;y+=dy;
                    int v=0;
                    if(unsigned(x)<W&&unsigned(y)<W){
                        int q=y*W+x;
                        auto it=after.find(q);
                        v=it==after.end()?grid[q]:it->second;
                    }
                    checks++;
                    if(before!=v){fits=false;break;}
                }
                if(!fits)break;
            }
            if(fits)return {p,dx,dy,j,checks};
        }
        return {};
    }
    void run(int n,I limit,const string& word){
        int len=word.size();need(len>0&&len<4000&&limit>=0&&word.find('R')!=string::npos);
        int wait[4096];
        int dist=0;
        for(int j=2*len-1;j>=0;--j){
            dist=word[j%len]=='R'?0:dist+1;
            wait[j%len]=dist;
        }
        fill(grid.begin(),grid.end(),0);
        Result best;
        Proof proof;
        I time=0,markers=0,hits=0,r=0;
        int u=O,h=0;
        for(;r<=limit+58;r++){
            if(u<W||u>=W*(W-1)||u%W==0||u%W==W-1)break;
            int k[]={u,u+D[(h+3)&3],u+D[(h+3)&3]-D[h],u-D[h]};
            int gap=min(min(4*wait[grid[k[0]]],4*wait[grid[k[1]]]+1),
                        min(4*wait[grid[k[2]]]+2,4*wait[grid[k[3]]]+3));
            for(int j=0;j<4;++j){
                int v=grid[k[j]]+(gap+3-j)/4;
                grid[k[j]]=v>=len?v-len:v;
            }
            time+=gap;u=k[gap&3];h=(h+4-(gap&3))&3;
            g[r&127]=gap;t[r&127]=time;
            need(word[grid[u]]=='R');
            if(r>=58&&g[(r-57)&127]==0&&g[(r-56)&127]==0&&g[(r-55)&127]==1&&g[(r-54)&127]==2){
                Result hit=compare(n,r-58);
                need(hit.score>=4);
                markers++;
                if(hit.score>best.score)best=hit;
                if(hit.score==58)hits++;
            }
            if(r==limit+58 || ((r&511)==0 && (abs(u%W-R)>3400 || abs(u/W-R)>3400))){
                proof=prove(word,u,h,r);
                if(proof.period||r==limit+58)break;
            }
            grid[u]=grid[u]+1==len?0:grid[u]+1;
            h=(h+1)&3;u+=D[h];time++;
        }
        bool boundary=u<W||u>=W*(W-1)||u%W==0||u%W==W-1;
        cout<<n<<','<<len<<','<<limit<<','<<boundary<<','<<r<<','<<time<<','<<u%W-R<<','<<u/W-R<<','<<h<<','
            <<markers<<','<<hits<<','<<best.score<<','<<best.right<<','<<best.start<<','
            <<best.a<<','<<best.b<<','<<best.c<<','<<proof.period<<','<<proof.dx<<','<<proof.dy<<','
            <<proof.rights<<','<<proof.checks<<endl;
    }
};
int main(){
    Walker w;
    int n;I cap;string s;
    while(cin>>n>>cap>>s)w.run(n,cap,s);
}
