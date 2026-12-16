// Capture the 13 forward diagonals at the first two-block match.
// This walker stores actual cumulative visits. The leading term is visits modulo n.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <vector>
#include <stdexcept>
using namespace std;
using I=int64_t;
constexpr int W=8192, R=W/2, O=R*W+R;
constexpr int dir[]={W,1,-W,-1}, dx[]={0,1,0,-1}, dy[]={1,0,-1,0};
static void need(bool v){if(!v)throw runtime_error("trail check");}
int main(int argc,char **argv){
    need(argc==4);
    int n=atoi(argv[1]),m=n-2;
    I at=atoll(argv[2]),end=atoll(argv[3]);
    need(n>=5&&n<=689&&at>=0&&end>=at);
    vector<uint32_t> count(W*W);
    vector<uint16_t> wait(W*W,m);
    int u=O,h=0;I t=0;
    for(I r=0;;r++) {
        int q=u,v=h,best=4*n,corner=-1,place=0;
        need(u>W&&u<W*(W-1)&&u%W!=0&&u%W!=W-1);
        int z[4];
        for(int j=0;j<4;j++){
            z[j]=q;
            int cost=4*wait[q]+j;
            if(cost<best){best=cost;corner=j;place=q;}
            v=(v+3)%4;q+=dir[v];
        }
        for(int j=0;j<4;j++){
            int k=(best+3-j)/4;
            need(wait[z[j]]>=k && count[z[j]]<UINT32_MAX-10000);
            count[z[j]]+=k;
            wait[z[j]]-=k;
        }
        u=place;h=(h+4-corner)&3;t+=best;
        need(count[u]%n==unsigned(m));
        if(r==at||r==end){
            int a=h,b=(h+3)%4;
            printf("start %lld %lld %d %d %d\n",(long long)r,(long long)t,u%W-R,u/W-R,h);
            for(int i=-5;i<W;i++)for(int d=-6;d<=6;d++){
                int j=i+d,xx=u%W+dx[a]*i+dx[b]*j, yy=u/W+dy[a]*i+dy[b]*j;
                if(unsigned(xx)>=W||unsigned(yy)>=W)continue;
                if(auto c=count[yy*W+xx])printf("cell %d %d %u\n",i,j,c);
            }
            if(r==end) break;
        }
        ++count[u];wait[u]=n-1;h=(h+1)%4;u+=dir[h];++t;
    }
}
