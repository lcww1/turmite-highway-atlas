// Reconstruct minima and all exported witnesses from the ordered route only.
// No access to any simulated transient, starting board, or forward-ray table.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
int mod(int v,int d){int u=v%d;return u<0?u+d:u;}
struct Event {
#ifdef LARGE17
    uint64_t index:29;
    int64_t q:4;
    uint64_t residue:15;
    int64_t line:16;
    Event(int l,int r,int qt,int j):index(j),q(qt),residue(r),line(l){
        assert(int(index)==j && int(q)==qt && int(residue)==r && int(line)==l);
    }
#else
    int line,residue,q,index;
#endif
    bool operator<(const Event& a)const{
        if(line!=a.line)return line<a.line;
        if(residue!=a.residue)return residue<a.residue;
        if(q!=a.q)return q>a.q;
        return index<a.index;
    }
};
struct S {
    int x,y,c,count;
    bool operator<(const S&b)const{return x!=b.x?x<b.x:y<b.y;}
};
struct Eval{
    int minimum=INT32_MAX, maximum=0, phase=-1,ties=0,initial=0;
    void add(int i,int v){
        if(i==0)initial=v;
        if(v<minimum){minimum=v;phase=i;ties=0;}
        ties+=v==minimum;
        maximum=max(maximum,v);
    }
    void save(ostream& o){o<<","<<initial<<","<<minimum<<","<<maximum<<","<<phase<<","<<ties;}
};
const int east[4]={0,1,0,-1},north[4]={1,0,-1,0};
struct Counters {
    int g;
    map<pair<int,int>,vector<int>> visits;
    void add(int line,int orientation,int x){
        auto& v=visits[{line,orientation}];
        if(v.empty())v.resize(g);
        ++v[mod(x,g)];
    }
    // Test all divisor shifts on undirected occupancy, then with multiplicities.
    int least(bool weighted){
        for(int d=1;d<g;++d)if(g%d==0){
            bool ok=true;
            for(auto& [key,a]:visits){
                for(int j=d;j<g;++j){
                    if(weighted?(a[j]!=a[j-d]):((a[j]==0)!=(a[j-d]==0))){ok=false;break;}
                }
                if(!ok)break;
            }
            if(ok)return d;
        }
        return g;
    }
};
int main(int argc,char**argv){
    assert(argc==3);
#ifdef LARGE17
    static_assert(sizeof(Event)==8);
#endif
    string tag=argv[1],dir=argv[2];
    ifstream meta(tag+".meta"),labels(tag+".bin",ios::binary);
    ofstream scores(dir+"/route.csv"),seeds(dir+"/recovered.csv"),links(dir+"/giant-edges.csv"),transfer(dir+"/common.csv"),hist(dir+"/visits.csv");
    scores<<"word,site_orbits,peak_visits,turn_initial,turn_min,turn_max,turn_phase,turn_ties,read_initial,read_min,read_max,read_phase,read_ties,unique_colours_at_turn_min,exact_at_turn_phase,x,y,h,norm_dx,norm_dy,edge_dx,edge_dy,weighted_dx,weighted_dy,edges_per_repeat\n";
    seeds<<"word,x,y,colour,choices\n";
    links<<"word,lower,orientation,x_mod,edges,crossings\n";
    transfer<<"word,x,y,colour,required_visits\n";
    hist<<"word,visits,site_classes\n";
    string w;int P,dx,dy,x0,y0,h0,edges;
    int total=0;
    while(meta>>w>>P>>dx>>dy>>x0>>y0>>h0>>edges){
        const bool giant=P>100000;
        if(giant||total%200==0)cerr<<total<<" "<<w<<"\n";
        int g=gcd(abs(dx),abs(dy)),u=dx/g,v=dy/g;
        int a=0,b=0;
        if(v==0)a=u;
        else {while((1-a*u)%v)++a;b=(1-a*u)/v;}
        assert(a*u+b*v==1);
        int n=w.size();
        vector<uint8_t> read(P);
        labels.read(reinterpret_cast<char*>(read.data()),P);assert(labels.gcount()==P);
        vector<Event> e;
        e.reserve(P);
        Counters edgeset{g,{}},projection{g,{}};
        int x=x0,y=y0,h=h0;
        for(int j=0;j<P;++j){
            int longi=x*a+y*b,rem=mod(longi,g);
            e.push_back({u*y-v*x,rem,(longi-rem)/g,j});
            h=mod(h+(w[read[j]]=='L'?-1:1),4);
            int X=x+east[h],Y=y+north[h],p=min(x,X),q=min(y,Y);
            edgeset.add(u*q-v*p,x==X?1:0,a*p+b*q);
            if(giant){
                assert(abs(dx)==abs(dy));
                int sign=((dx>0)==(dy>0))?1:-1;
                int rel=y-sign*x,last=Y-sign*X;
                projection.add(min(rel,last),x==X?1:0,sign*(rel<last?x:X));
            }
            x=X;y=Y;
        }
        assert(x==x0+dx&&y==y0+dy&&h==h0);
        int fundamental=edgeset.least(false),weighted=edgeset.least(true);
        int occ=0;
        for(auto& [key,r]:edgeset.visits)for(int j=0;j<fundamental;++j)occ+=r[j]>0;
        if(edges<0){cerr<<"Geometry "<<occ<<" x "<<fundamental<<" weighted "<<weighted<<"\n";}
        else assert(occ==edges);
        if(giant){
            assert(projection.least(false)==fundamental);
            int minl=projection.visits.begin()->first.first,maxl=projection.visits.rbegin()->first.first;
            for(int k=minl;k<=maxl;++k)for(int t:{0,1}){
                auto& counts=projection.visits[{k,t}];
                for(int i=0;i<fundamental;++i){
                    int c=0,num=0;
                    if(!counts.empty())for(int z=i;z<g;z+=fundamental){c+=counts[z];num+=counts[z]>0;}
                    assert(num==0||num==g/fundamental);
                    links<<w<<","<<k<<","<<(t?'N':'W')<<","<<i<<","<<(num>0)<<","<<c<<"\n";
                }
            }
        }
        sort(e.begin(),e.end());
        vector<int8_t> dturn(P),dread(P);
        int turns=0,exact=0,peak=0,rays=0;
        if(giant)cerr<<"Sorted "<<P<<" visits\n";
        map<int,int> counts;
        // For every allowed initial colour, compare the prescribed suffix to its cyclic letters.
        assert(n<=17);int lcp[17][17]{};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            int k=0;
            while(k<n && w[(i+k)%n]==w[(j+k)%n])++k;
            lcp[i][j]=k==n?INT32_MAX:k;
        }
        for(int i=0,r;i<P;i=r){
            for(r=i+1;r<P&&e[r].line==e[i].line&&e[r].residue==e[i].residue;++r){}
            int N=r-i;
            ++rays;
            if(giant&&N>peak){
                cerr<<"New peak "<<N<<" class "<<int(e[i].line)<<" "<<int(e[i].residue)<<"\n";
            }
            peak=max(peak,N);++counts[N];
            for(int t=i;t<r;++t){
                auto& z=e[t];
                int k=t-i,remain=r-t;
                assert(read[z.index]==k%n);
                int cost=remain>lcp[k%n][0],restricted=k%n!=0;
                if(t>i){
                    int mult=e[t-1].q-z.q;
                    turns+=cost*mult;
                    exact+=restricted*mult;
                }
                dturn[z.index]=(remain-1>lcp[(k+1)%n][0])-cost;
                dread[z.index]=(remain>1&&((k+1)%n)!=0)-restricted;
            }
        }
        for(auto [visits,number]:counts)hist<<w<<","<<visits<<","<<number<<"\n";
        Eval T,Q;
        int xbest=0,ybest=0,dir=0,exactAtBest=0;
        x=x0;y=y0;h=h0;
        for(int j=0;j<P;++j){
            if(turns<T.minimum){xbest=x;ybest=y;dir=h;exactAtBest=exact;}
            T.add(j,turns);Q.add(j,exact);
            turns+=dturn[j];exact+=dread[j];
            h=mod(h+(w[read[j]]=='L'?-1:1),4);
            x+=east[h];y+=north[h];
        }
        assert(turns==T.initial && exact==Q.initial && turns>=0&&T.minimum>=0);
        // At the best cut, every phase before it moves forward by one copy.
        // Sort order j - P*q is unchanged, so the same ranks still apply.
        vector<S> solution;
        int unique=0;
        for(int i=0,r;i<P;i=r){
            for(r=i+1;r<P&&e[r].line==e[i].line&&e[r].residue==e[i].residue;++r){}
            int prev=e[i].q+(e[i].index<T.phase);
            for(int t=i+1;t<r;++t){
                auto z=e[t];
                int now=z.q+(z.index<T.phase);
                assert(prev>=now);
                if(now==prev)continue;
                int k=t-i,remain=r-t;
                int val=-1,choices=0;
                for(int offset=n-1;offset>=0;--offset)if(remain<=lcp[k%n][offset]){
                    val=offset;++choices;
                }
                assert(val>=0);
                if(val)for(int q=now;q<prev;++q){
                    int m=q*g+z.residue;
                    x=u*m-b*z.line-xbest;
                    y=v*m+a*z.line-ybest;
                    for(int t=0;t<dir;++t){int tmp=x;x=-y;y=tmp;}
                    solution.push_back({x,y,val,choices});unique+=choices==1;
                    if(giant)transfer<<w<<","<<x<<","<<y<<","<<k<<","<<remain<<"\n";
                }
                prev=now;
            }
        }
        assert((int)solution.size()==T.minimum);
        sort(solution.begin(),solution.end());
        for(auto& s:solution)seeds<<w<<","<<s.x<<","<<s.y<<","<<s.c<<","<<s.count<<"\n";
        x=dx;y=dy;
        for(int t=0;t<dir;++t){int z=x;x=-y;y=z;}
        scores<<w<<","<<rays<<","<<peak;T.save(scores);Q.save(scores);
        scores<<","<<unique<<","<<exactAtBest<<","<<xbest<<","<<ybest<<","<<dir<<","<<x<<","<<y
              <<","<<u*fundamental<<","<<v*fundamental<<","<<u*weighted<<","<<v*weighted<<","<<occ<<"\n";
        ++total;
    }
    assert(meta.eof() && labels.peek()==EOF && scores && seeds && links && transfer && hist);
    cerr<<"All "<<total<<" route-only checks passed.\n";
}
