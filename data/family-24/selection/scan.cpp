// Exhaustive prefix scan and independent translated-ray check from blank.
// Input arguments: length and right-turn index of a proposed witness.
// Length six instead uses a physical lower bound. No split or orbit type is input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using I = int64_t;
constexpr int R=4096, W=2*R, O=R*W+R;
constexpr int D[]={W,1,-W,-1};
static void need(bool ok) { if(!ok) throw runtime_error("check failed"); }
static bool inside(int p) {
    return p>=W && p<W*(W-1) && (p%W)>0 && (p%W)<W-1;
}
struct Check {
    int p=0,dx=0,dy=0,rights=0;
    I comparisons=0;
    vector<int> gaps;
};
Check test(vector<uint16_t>& tape,int n,int u,int h,int p) {
    int z=u,dir=h,rights=0;
    vector<int> dirs, gaps, touched;
    vector<pair<int,int>> undo;
    for(int t=0;t<p;++t) {
        need(inside(z));
        touched.push_back(z);
        int b=tape[z];
        undo.emplace_back(z,b);
        if(b==0){++rights;gaps.push_back(0);}
        else {need(!gaps.empty());++gaps.back();}
        dir=(dir+(b==0?1:3))%4;
        dirs.push_back(dir);
        tape[z]=b==0?n-1:b-1;
        z+=D[dir];
    }
    int dx=z%W-u%W,dy=z/W-u/W;
    bool ok=(dx||dy)&&dir==h&&tape[z]==0;
    I checks=0;
    if(ok) {
        for(int q=1;q<p;q++) if(p%q==0 && equal(dirs.begin()+q,dirs.end(),dirs.begin())) ok=false;
    }
    // The endpoint is in tape. Save every changed site's initial value.
    sort(touched.begin(),touched.end());
    touched.erase(unique(touched.begin(),touched.end()),touched.end());
    vector<int> prior;
    for(int k:touched) prior.push_back(tape[k]);
    for(auto i=undo.rbegin();i!=undo.rend();++i) tape[i->first]=i->second;
    if(ok) for(int k:touched) {
        int x=k%W,y=k/W;
        while(unsigned(x)<W && unsigned(y)<W) {
            int a=tape[y*W+x];
            x+=dx;y+=dy;
            int b=n-2;
            if(unsigned(x)<W && unsigned(y)<W) {
                int pos=y*W+x;
                auto j=lower_bound(touched.begin(),touched.end(),pos);
                b=(j==touched.end()||*j!=pos)?tape[pos]:prior[j-touched.begin()];
            }
            ++checks;
            if(a!=b){ok=false;break;}
        }
        if(!ok)break;
    }
    if(!ok)return {};
    return {p,dx,dy,rights,checks,gaps};
}

struct Match {int a=-1,b=-1,c=-1,score=0;};
struct Scan {
    I hist[59]={};
    int g[128]={};
    I first[59]={};
    Match best[59];
    int n,m;
    Scan(int len):n(len),m(len-2){}
    Match score(int r) {
        Match d;
        auto gap=[&](int j){return g[(r+j)&127];};
        int a=gap(10)/4-2, b=gap(14)/4-1,c=gap(22)/4;
        for(int h=0;h<2;h++) {
            int pattern[]={0,0,1,2,8,4,4*(m-1),4*(m-1),2,4*(a+2),4*a+2,2,8,
                4*(b+1),4*b,4*(m-1),1,8,2,1,4*m,4*c,4*c,1,4*(m-1)+2,4*(m-1),0,1,4*m};
            for(int j=1;j<=29;++j) {
                if(j==10 && (a<0||a>n-5))return d;
                if(j==14 && (b<0||b>n-4))return d;
                if(j==22 && (c<0||c>n-2))return d;
                if(gap(h*29+j)!=pattern[j-1])return d;
                if(!h && j==10)d.a=a;
                if(!h && j==14)d.b=b;
                if(!h && j==22)d.c=c;
                ++d.score;
            }
            a=n-5-a;b=n-4-b;c=n-2-c;
        }
        return d;
    }
    void inspect(I r) {
        auto d=score(int(r&127));
        need(d.score>=4);
        if(!hist[d.score]++){first[d.score]=r;best[d.score]=d;}
    }
};
int main(int argc,char**argv) {
    need(argc==3);
    int n=atoi(argv[1]),m=n-2;
    I at=atoll(argv[2]);
    need(n>=5 && n<=689 && at>0);
    vector<uint16_t> tape(size_t(W)*W,m);
    Scan scan(n);
    Check winner;
    int u=O,h=0;
    I t=0,cap=-1;
    for(I r=0;;++r) {
        need(inside(u));
        int k[]={u,u+D[(h+3)&3],u+D[(h+3)&3]-D[h],u-D[h]};
        int g=min(min(4*tape[k[0]],4*tape[k[1]]+1),min(4*tape[k[2]]+2,4*tape[k[3]]+3));
        for(int j=0;j<4;++j)tape[k[j]]-=(g+3-j)/4;
        u=k[g&3];h=(h+4-(g&3))&3;t+=g;
        need(tape[u]==0);
        scan.g[r&127]=g;
        // A candidate at right i is scored after all 58 following gaps exist.
        if(r>=58 && scan.g[(r-54)&127]==2 && scan.g[(r-55)&127]==1 &&
            scan.g[(r-56)&127]==0 && scan.g[(r-57)&127]==0) scan.inspect(r-58);
        if(cap<0 && (n==6?t>=at:r==at)) {
            cap=r;
            for(int p:{56*n-52,80*n-68,988}) {
                if(p==988 && n!=6)continue;
                auto v=test(tape,n,u,h,p);
                if(v.p) {need(!winner.p);winner=v;}
            }
            need(winner.p>0);
            cout<<n<<' '<<r<<' '<<t<<' '<<u%W-R<<' '<<u/W-R<<' '<<h<<' '<<winner.p<<' '<<winner.dx<<' '<<winner.dy<<' '<<winner.rights<<' '<<winner.comparisons<<'\n';
            for(int j:winner.gaps)cout<<j<<' ';
            cout<<'\n';
        }
        if(cap>=0 && r==cap+58)break;
        tape[u]=n-1;h=(h+1)&3;u+=D[h];++t;
    }
    for(int s=4;s<=58;s++)if(scan.hist[s]) {
        auto d=scan.best[s];
        cout<<s<<' '<<scan.hist[s]<<' '<<scan.first[s]<<' '<<d.a<<' '<<d.b<<' '<<d.c<<'\n';
    }
}
