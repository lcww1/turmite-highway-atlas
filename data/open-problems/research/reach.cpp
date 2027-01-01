// First K LLRRL excursions in x>=0, arbitrary entries at even y.
// A base-6 digit is zero for untouched, 1..5 for colours 0..4.
#include <algorithm>
#include <cstring>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

#include <vector>
using namespace std;
constexpr int H=32, X=6, B=128;
using Row=uint16_t;
int power[X]={1,6,36,216,1296,7776};
constexpr int R=46656;
uint8_t digit[R][X],mask[R];
Row field[2*B];

struct Pool{
    vector<Row> a;
    size_t count=0;
};
Pool states[32];
vector<uint32_t> table;
struct Write{int y;Row r;};
Write undo[8192];
int ptr;
int level,K;
struct Stats{
    long long trials=0,hits=0;
    int longest=0,deepest=0,lat=0;
    inline void accept(int t,int deep,int lateral){
        hits++;longest=max(longest,t);deepest=max(deepest,deep);lat=max(lat,lateral);
    }
};
Stats data1[32],extra;
void check(bool b){if(!b)throw runtime_error("proof guard failed");}

void save(int lo,int hi){
    const int n=hi-lo;
    check(n<=H);
    auto& p=states[level];
    size_t m=table.size()-1;
    uint64_t h=1;
    for(int i=lo;i<hi;++i) h=(h^field[i])*1099511628211ull;
    size_t j=(h^(h>>29))&m;
    auto& a=p.a;
    while(table[j]){
        auto b=a.data()+table[j]-1;
        if(*b==n && !memcmp(b+1,field+lo,n*sizeof(Row)))return;
        j=(j+1)&m;
    }
    check(p.count<m && a.size()<UINT32_MAX);
    check(a.size()+n+1<=a.capacity());
    table[j]=uint32_t(a.size()+1);
    a.push_back(Row(n));
    a.insert(a.end(),field+lo,field+hi);
    ++p.count;
}

inline void revert(int start){
    while(ptr>start){--ptr;field[undo[ptr].y]=undo[ptr].r;}
}

inline void step(int& x,int& y,int& d,int c){
    check(ptr<int(size(undo)));
    undo[ptr++]={y,field[y]};
    d=(d+((c==3 || c==4)?1:3))&3;
    field[y]+=(c?c%5+1-c:2)*power[x];
    x+=(d==1)-(d==3);
    y+=(d==0)-(d==2);
}

// A single previous component uses all k-1 entries. With its field
// still in place, extend it from every possibly contacting height.
void extend(int lo,int hi){
    int start=ptr;
    for(int y0=lo;y0<hi;y0+=2){
        if(!((mask[field[y0]]|mask[field[y0+1]])&1))continue;
        ++extra.trials;
        int x=0,y=y0,d=1,deep=0,lat=0;
        while(x>=0){
            check(x<X && y>=H && y<2*B-H);
            deep=max(deep,x);lat=max(lat,abs(y-y0));
            step(x,y,d,digit[field[y]][x]);
        }
        extra.accept(ptr-start,deep,lat);
        revert(start);
    }
}

void search(int x,int y,int d,int t,int deep,int lat,int remaining,int lo,int hi){
    auto& stats=data1[level];++stats.trials;
    int start=ptr;
    while(x>=0){
        check(x<X && y>=H && y<2*B-H);
        deep=max(deep,x);lat=max(lat,abs(y-B));
        int c=digit[field[y]][x];
        if(c==0 && remaining>0){
            for(int j=1;j<=min(remaining,K-2);++j){
                auto& a=states[j].a;
                for(size_t r=0;r<a.size();){
                    int n=a[r++];
                    auto p=a.data()+r;
                    r+=n;
                    for(int i=y%2;i<n;i+=2){
                        if(!(mask[p[i]]&(1<<x)))continue;
                        int shift=y-i;
                        int u=0;
                        while(u<n && !(mask[p[u]]&mask[field[shift+u]]))++u;
                        if(u<n)continue;
                        for(int b=0;b<n;++b)field[shift+b]+=p[b];
                        search(x,y,d,t,deep,lat,remaining-j,min(lo,shift),max(hi,shift+n));
                        for(int b=0;b<n;++b)field[shift+b]-=p[b];
                    }
                }
            }
        }
        lo=min(lo,y&~1);hi=max(hi,y+1);
        step(x,y,d,c);
        ++t;
    }
    if(!remaining){
        stats.accept(t,deep,lat);
        if(level<K-1)save(lo,hi);
        if(level==K-1)extend(lo,hi);
    }
    revert(start);
}

int main(int argc,char** argv){
    check(argc==2);
    K=stoi(argv[1]);
    check(K>=2 && K<=30);
    for(int r=0;r<R;++r)for(int x=0;x<X;++x){
        digit[r][x]=(r/power[x])%6;
        if(digit[r][x])mask[r]|=1<<x;
    }
    cout<<"k,trials,returns,stored,rows,moves,depth,lateral"<<endl;
    for(level=1;level<=K;++level){
        auto& p=states[level];
        if(level<K-1){
            size_t n=128;
            auto& q=states[level-1];
            while(n<3*q.count)n*=2;
            table.assign(n,0);
            p.a.reserve(max(size_t(4096),q.a.size()*(level<18?6:5)/2));
        }else vector<uint32_t>().swap(table);
        search(0,B,1,0,0,0,level-1,B,B);
        auto& s=data1[level];
        cout<<level<<','<<s.trials<<','<<s.hits<<','<<p.count<<','<<p.a.size()<<','<<s.longest<<','<<s.deepest<<','<<s.lat<<endl;
    }
    cout<<"extension,"<<extra.trials<<','<<extra.hits<<",0,0,"<<extra.longest<<','<<extra.deepest<<','<<extra.lat<<endl;
}
