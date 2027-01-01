// OP-06 fresh half-plane search. Connected components as in ../fresh.cpp.
// Each five-bit digit marks an unused cell (0) or one plus its colour.
// A history ends at the first x = 24, even if the excursion might return.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
constexpr int K=15, H=38, X=24, B=128;
using Row=__uint128_t;
void check(bool b){ if(!b)throw runtime_error("proof guard failed"); }
const string rules[]={"","LLRLRRLLLRLLLLLLLLLRL","LLRLRRLLLRLLLLRRLLLRR"};
string rule;
int digit(Row v,int x){return (v>>(5*x))&31;}
Row mask(Row v){
    constexpr Row bottom=((Row(-1)>>8)/31); // bits 0,5,...,115
    return (v | v>>1 | v>>2 | v>>3 | v>>4)&bottom;
}
struct State {
    array<Row,H> v{};
    int n=0;
};
Row field[2*B];
vector<vector<State>> states;
vector<State> fresh;
vector<uint32_t> locations;
void save(const State& q){
    size_t m=locations.size()-1;
    size_t h=1;
    for(int i=0;i<q.n;++i)h=(h^size_t(q.v[i])^size_t(q.v[i]>>64))*1099511628211ull;
    size_t j=(h^(h>>29))&m;
    while(locations[j]){
        if(fresh[locations[j]-1].v==q.v)return;
        j=(j+1)&m;
    }
    check(fresh.size()<m);
    fresh.push_back(q);
    locations[j]=fresh.size();
}
using Cell=pair<int,int>;
// Verify every forward ray from a departure against a copy translated by (2,2).
// The branch has spent at least 12 prior entries. At level <=14 any unexposed
// component is a single blank start, hence cannot affect x >= 1.
bool tail(int y,int period){
    map<Cell,int> prior;
    for(int j=0;j<2*B;++j)for(int x=1;x<X;++x)
        if(int c=digit(field[j],x))prior[{x,j}]=c-1;
    auto after=prior;
    vector<Cell> visits;
    int x=X,d=1,y0=y,r=X-1;
    for(int i=0;i<period;++i){
        if(x<1)return false;
        visits.emplace_back(x,y);
        r=max(r,x);
        int& c=after[{x,y}];
        d=(d+(rule[c]=='R'?1:3))%4;
        c=(c+1)%21;
        x+=(d==1)-(d==3);
        y+=(d==0)-(d==2);
    }
    if(x!=X+2 || y!=y0+2 || d!=1)return false;
    for(auto [u,v]:visits)
        for(;u<=r;u+=2,v+=2)
            if(prior[{u,v}]!=after[{u+2,v+2}])return false;
    return true;
}
struct Write{int y;Row r;};
int k,longest,deepest,lateral,reached,first,mincost,p168,p196;
long long trials,hits;
void search(int x,int y,int d,int t,int deep,int lat,int remaining,int lo,int hi){
    ++trials;
    vector<Write> undo;
    while(x>=0 && x<X){
        check(y>=H && y<2*B-H && t<10000);
        deep=max(deep,x);lat=max(lat,abs(y-B));
        int c=digit(field[y],x);
        if(c==0 && remaining>0){
            for(int j=1;j<=remaining;++j)for(const State& p:states[j]){
                for(int a=y%2;a<p.n;a+=2){
                    if(!digit(p.v[a],x))continue;
                    int shift=y-a;
                    check(shift>=0 && shift+p.n<=2*B);
                    int u=0;
                    while(u<p.n && !(mask(p.v[u])&mask(field[shift+u])))++u;
                    if(u<p.n)continue;
                    for(int b=0;b<p.n;++b)field[shift+b]+=p.v[b];
                    search(x,y,d,t,deep,lat,remaining-j,min(lo,shift),max(hi,shift+p.n));
                    for(int b=0;b<p.n;++b)field[shift+b]-=p.v[b];
                }
            }
        }
        undo.push_back({y,field[y]});
        lo=min(lo,y&~1);hi=max(hi,y+1);
        int old=c?c-1:0;
        d=(d+(rule[old]=='R'?1:3))%4;
        field[y]^=Row(c^((old+1)%21+1))<<(5*x);
        x+=(d==1)-(d==3);
        y+=(d==0)-(d==2);
        ++t;
    }
    if(x==X){
        ++reached;
        int spent=k-1-remaining;
        check(d==1 && t%4==0 && spent>=12);
        int cost=spent+t/4-X/2;
        check(cost>=K*X);
        mincost=min(mincost,cost);
        first=min(first,t);
        if(k<=14){
            if(tail(y,168))++p168;
            else {check(k==14 && tail(y,196));++p196;}
        }
    }else if(!remaining){
        ++hits;
        deepest=max(deepest,deep);lateral=max(lat,lateral);longest=max(t,longest);
        if(k<K){
            check(hi-lo<=H);
            State q;
            q.n=hi-lo;
            copy(field+lo,field+hi,q.v.begin());
            save(q);
        }
    }
    for(auto i=undo.rbegin();i!=undo.rend();++i)field[i->y]=i->r;
}
int main(){
    cout<<"word,k,trials,returns,stored,moves,depth,lateral,reached,min_moves,min_west,lag168,lag196"<<endl;
    for(int id:{1,2}){
        rule=rules[id];
        check(rule.size()==21);
        states.clear();
        states.emplace_back();
        for(k=1;k<=K;++k){
            longest=deepest=lateral=trials=hits=reached=p168=p196=0;
            first=mincost=100000;
            if(k<K){
                size_t n=128;
                while(n<states.back().size()*5)n*=2;
                locations.assign(n,0);
                fresh.reserve(max(size_t(32),4*states.back().size()));
            }
            search(0,B,1,0,0,0,k-1,B,B);
            states.emplace_back();
            states.back().swap(fresh);
            for(Row v:field)check(v==0);
            cout<<id<<','<<k<<','<<trials<<','<<hits<<','<<states.back().size()<<','
                <<longest<<','<<deepest<<','<<lateral<<','<<reached<<','
                <<(reached?first:0)<<','<<(reached?mincost:0)<<','
                <<(k<=14?p168:-1)<<','<<(k<=14?p196:-1)<<endl;
        }
    }
}
