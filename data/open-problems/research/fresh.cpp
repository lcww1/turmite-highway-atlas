// First K LLRRL excursions in x>=0, arbitrary entries at even y.
// A base-6 digit is zero for untouched, 1..5 for colours 0..4.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

#include <vector>
using namespace std;
constexpr int H=32, X=6, B=128;
using Row=uint16_t;
struct State {
    array<Row,H> v{};
    uint8_t n=0;
    bool operator==(const State& q) const {return v==q.v;}
};
struct Hash {
    size_t operator()(const State& p) const {
        size_t h=1;
        for(int i=0;i<p.n;++i) h=(h^p.v[i])*1099511628211ull;
        return h;
    }
};
int power[X]={1,6,36,216,1296,7776};
constexpr int R=46656;
uint8_t digit[R][X],mask[R];
Row field[2*B];
vector<vector<State>> states;
vector<State> fresh;
vector<uint32_t> locations;
void save(const State& q){
    size_t mask=locations.size()-1;
    size_t h=Hash{}(q);
    h ^= h >> 29;
    size_t j=h&mask;
    while(locations[j]){
        if(fresh[locations[j]-1]==q)return;
        j=(j+1)&mask;
    }
    if(fresh.size()>=mask)throw runtime_error("capacity guard");
    fresh.push_back(q);
    locations[j]=fresh.size();
}
struct Write{int y;Row r;};
int longest,deepest,lateral,K;
long long trials,hits;
void check(bool b){if(!b)throw runtime_error("proof guard failed");}
void search(int x,int y,int d,int t,int deep,int lat,int remaining,int lo,int hi) {
    ++trials;
    vector<Write> undo;
    while(x>=0){
        check(x<X && y>=H && y<2*B-H && t<10000);
        deep=max(deep,x);lat=max(lat,abs(y-B));
        int c=digit[field[y]][x];
        if(c==0 && remaining>0){
            for(int j=1;j<=remaining;++j)for(const State& p:states[j]){
                for(int a=y%2;a<p.n;a+=2){
                    if(!(mask[p.v[a]]&(1<<x)))continue;
                    int shift=y-a;
                    check(shift>=0 && shift+p.n<=2*B);
                    int u=0;
                    while(u<p.n && !(mask[p.v[u]]&mask[field[shift+u]]))++u;
                    if(u<p.n) continue;
                    for(int b=0;b<p.n;++b) field[shift+b]+=p.v[b];
                    search(x,y,d,t,deep,lat,remaining-j,min(lo,shift),max(hi,shift+p.n));
                    for(int b=0;b<p.n;++b) field[shift+b]-=p.v[b];
                }
            }
        }
        undo.push_back({y,field[y]});
        lo=min(lo,y&~1);hi=max(hi,y+1);
        if(!c)c=1;
        d=(d+((c==3 || c==4)?1:3))%4;
        field[y]+=(c%5+1-digit[field[y]][x])*power[x];
        x+=(d==1)-(d==3);
        y+=(d==0)-(d==2);
        ++t;
    }
    if(!remaining){
        ++hits;
        deepest=max(deepest,deep);lateral=max(lat,lateral);longest=max(t,longest);
        if(int(states.size())<K){
            check(hi-lo<=H);
            State q;
            q.n=hi-lo;
            copy(field+lo,field+hi,q.v.begin());
            save(q);
        }
    }
    for(auto i=undo.rbegin();i!=undo.rend();++i)field[i->y]=i->r;
}
int main(int argc,char**argv){
    check(argc==2);
    K=stoi(argv[1]);
    for(int r=0;r<R;++r)for(int x=0;x<X;++x){
        digit[r][x]=(r/power[x])%6;
        if(digit[r][x])mask[r]|=1<<x;
    }
    states.emplace_back();
    cout<<"k,trials,returns,stored,moves,depth,lateral"<<endl;
    for(int k=1;k<=K;++k){
        longest=deepest=lateral=0;
        trials=hits=0;
        if(k<K){
            size_t n=128;
            while(n<states.back().size()*4)n*=2;
            locations.assign(n,0);
            fresh.reserve(max(size_t(32),3*states.back().size()));
        }
        search(0,B,1,0,0,0,k-1,B,B);
        states.emplace_back();
        states.back().swap(fresh);
        cout<<k<<','<<trials<<','<<hits<<','<<states.back().size()<<','<<longest<<','<<deepest<<','<<lateral<<endl;
    }
}
