// Independent blank trajectories. Test actual departure counts on the entire protected zone.
// Targets, from target.history, are in a local frame facing east. Inputs are tab/space separated.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
#ifndef REF
#define REF 7
#endif
constexpr int nref=REF, classes=(REF-4)*(REF-3)*(REF-1);
static_assert(REF>=5);
#ifndef LANES
#define LANES 6
#endif
constexpr int S=2048, O=S/2, N=S*S, L=LANES, maxval=32767;
constexpr int step[4]={S,1,-S,-1}, lo[13]={3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5};
void need(bool b){if(!b)throw runtime_error("invalid input or grid");}
int target[classes][13][11];
struct Lane {
    uint32_t *g;
    uint8_t choice[maxval+1];
    int p=0,h=0, xmin=O,xmax=O,ymin=O,ymax=O;
    int t=-1,j=-1,x=0,y=0,face=0;
    string w;
    Lane(): g(new uint32_t[N]()) {}
    ~Lane(){delete[] g;}
    void init(string word){
        need(!word.empty()&&word[0]=='L'&&word.find_first_not_of("LR")==string::npos);
        w=word;t=j=-1;h=0;p=O*S+O;
        need(word.size()<=maxval);
        for(int k=0;k<(int)word.size();k++)choice[k]=word[k]=='L'?3:1;
        int k=int(w.size());
        need(k<=maxval);
        for(;k<=maxval;k*=2)copy_n(choice,min(k,maxval+1-k),choice+k);
        xmin=xmax=ymin=ymax=O;
    }
    void clear(){
        for(int k=ymin;k<=ymax;k++)fill(g+k*S+xmin,g+k*S+xmax+1,0);
    }
    bool rect(){
        int x=p%S, y=p/S;
        if(x<72||x>=S-72||y<72||y>=S-72)return false;
        xmin=min(xmin,x-64);xmax=max(xmax,x+64);
        ymin=min(ymin,y-64);ymax=max(ymax,y+64);
        return true;
    }
    __attribute__((noinline)) void probe(int k,int origin,int dir){
        int u=step[dir],v=step[(dir+3)&3];
        auto read=[&](int a,int b){return int(g[origin+u*a+v*b]);};
        int a=4*nref-6-read(-4,-3), b=4*nref-5-read(-2,-5), c=nref-2-read(3,-3);
        if(unsigned(a)>nref-5||unsigned(b)>nref-4||unsigned(c)>nref-2)return;
        int id=(a*(nref-3)+b)*(nref-1)+c;
        int px=origin%S, py=origin/S;
        // Coordinates along each ray increase together. Stop at the edge of the allocated grid.
        for(int i=0;i<13;i++){
            for(int r=lo[i];;r++){
                int s=r+i-6;
                int X=px+(dir==1?r:dir==3?-r:dir==0?-s:s);
                int Y=py+(dir==0?r:dir==2?-r:dir==1?s:-s);
                if(unsigned(X)>=S||unsigned(Y)>=S)break;
                if(g[X+S*Y]!=(r<5?target[id][i][r+5]:0))return;
            }
        }
        t=k;j=id;x=px-O;y=py-O;face=dir;
    }
};
struct State{int p,h;};
template<int I> inline void moveall(State* __restrict a,Lane* __restrict lanes,int k){
    if constexpr (I<L){
        Lane &r=lanes[I];
        int p=a[I].p,h=a[I].h;
        int z=r.g[p];
        if(z==nref-2 && r.t==-1 && r.g[p-3*step[h]-4*step[(h+3)&3]]==5*nref-1)r.probe(k,p,h);
        if(z>maxval)z=int(z%r.w.size());
        h=(h+r.choice[z])&3;
        r.g[p]++;
        a[I]={p+step[h],h};
        moveall<I+1>(a,lanes,k);
    }
}
int main(int argc,char **argv){
    need(argc==3);
    ifstream f(argv[1]);
    for(auto &d:target)for(auto &r:d)for(int &q:r)need(bool(f>>q));
    int limit=stoi(argv[2]);need(limit>=1);
    Lane lanes[L];
    State a[L];
    int tested=0,hit=0,boundary=0;
    auto start=chrono::steady_clock::now();
    for(;;){
        int n=0; string w;
        while(n<L && cin>>w)lanes[n++].init(w);
        if(!n)break;
        for(int i=n;i<L;i++)lanes[i].init(w=lanes[0].w);
        for(int i=0;i<L;i++)a[i]={lanes[i].p,0};
        for(int k=0;k<limit;k+=64){
            for(int i=0;i<L;i++){
                auto &r=lanes[i];
                r.p=a[i].p;
                if(!r.rect()){
                    if(i<n && r.t==-1){r.t=-2; boundary++; cout<<"edge "<<r.w<<" "<<k<<endl;}
                    a[i]={O*S+O,0};
                    r.p=a[i].p;
                    need(r.rect());
                }
            }
            int end=min(k+64,limit);
            for(int i=k;i<end;i++)moveall<0>(a,lanes,i);
        }
        for(int i=0;i<L;i++){
            auto &r=lanes[i];
            if(i<n&&r.j>=0){
                cout<<"hit "<<r.w<<" "<<r.t<<" "<<r.j<<" "<<r.x<<" "<<r.y<<" "<<r.face<<endl;
                hit++;
            }
            r.clear();
        }
        tested+=n;
    }
    cerr<<tested<<" "<<hit<<" "<<boundary<<" "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
