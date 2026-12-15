// C++17. Independent forward proof, exact onset checks, and phase-optimal finite starts.
// Input: prepare.py extracts only the expected labels and scalar claims from the atlas.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using byte_t = uint8_t;
struct Pt {int x,y;};
inline Pt operator+(Pt a,Pt b){return {a.x+b.x,a.y+b.y};}
inline Pt operator-(Pt a,Pt b){return {a.x-b.x,a.y-b.y};}
inline bool operator==(Pt a,Pt b){return a.x==b.x && a.y==b.y;}
inline Pt ccw(Pt a){return {-a.y,a.x};}
static constexpr Pt step[4]={{0,1},{1,0},{0,-1},{-1,0}};
struct Box{
    int a=0,b=0,c=0,d=0;
    inline void add(Pt z){a=min(a,z.x);b=max(b,z.x);c=min(c,z.y);d=max(d,z.y);}
    inline bool inside(Pt z)const{return a<=z.x && z.x<=b && c<=z.y && z.y<=d;}
};
template<class T> struct Grid{
    // A dense directory for nearby tiles and an associative directory elsewhere.
    // No finite board edge in either case.
#ifdef DEEP
    static constexpr int width=1024, side=64;
#else
    static constexpr int width=256, side=64;
#endif
    struct Tile {T cell[side*side]{};};
    vector<Tile*> table=vector<Tile*>(width*width);
    unordered_map<uint64_t,Tile*> extended;
    vector<unique_ptr<Tile>> storage;
    inline Tile*& slot(Pt z) {
        uint32_t x=(uint32_t(z.x)+width*side/2)/side;
        uint32_t y=(uint32_t(z.y)+width*side/2)/side;
        if ((x|y)<width)return table[x+width*y];
        return extended[uint64_t(x)+(uint64_t(y)<<32)];
    }
    inline int idx(Pt z){return (z.x&63)+64*(z.y&63);}
    inline T& operator[](Pt z){
        auto& tile=slot(z);
        if(!tile){
            storage.emplace_back(new Tile());
            tile=storage.back().get();
        }
        return tile->cell[idx(z)];
    }
    inline T get(Pt z){
        auto p=slot(z);return p?p->cell[idx(z)]:T{};
    }
};
struct Tot {int visits=0,left=0;};
struct Stop {Pt point; int h;byte_t colour;};
struct Summary{
    int low=INT32_MAX,high=-1,first=-1,howmany=0,initial=-1;
    void observe(int phase,int count){
        if(!phase)initial=count;
        if(count<low){low=count;first=phase;howmany=0;}
        if(count==low)++howmany;
        high=max(high,count);
    }
};
struct Case {
    string w,group;
    int P,path,pose,T,id,wind;
    Pt D;
    void audit(ifstream& labels, ostream& table,ostream& seeds,ostream& profiles){
        const int n=(int)w.size();
        assert(P>0 && path>0 && path<=pose && pose<=T && n<=17 && (D.x||D.y));
        vector<byte_t> expected(P);
        labels.read((char*)expected.data(),P);
        assert(labels.gcount()==P);
        Grid<byte_t> B;
        Grid<Tot> M;
        int turn[17]{},lcp[17][17]{};
        for(int a=0;a<n;++a){
            turn[a]=(w[a]=='L'?-1:1);
            for(int b=0;b<n;++b){
                int k=0;while(k<n&&w[(a+k)%n]==w[(b+k)%n])++k;
                lcp[a][b]=(k<n?k:INT32_MAX);
            }
        }
        Pt z{0,0};int h=0;
        Box box, block;
        vector<Stop> tail;
        tail.reserve(T-path+1);
        for(int t=0;t<T;++t){
            auto &c=B[z];
            if(t>=path-1)tail.push_back({z,h,c});
            h=(h+turn[c]+4)&3;
            c=(c+1==n?0:c+1);
            z=z+step[h];
            box.add(z);
        }
        const Pt head=z;const int heading=h;
        vector<Pt> occupied;
        vector<byte_t> out(P);
        int torque=0;
        for(int j=0;j<P;++j){
            auto &m=M[z];
            if(!m.visits)occupied.push_back(z);
            int c=(B[z]+m.visits)%n;
            assert(c==expected[j]);
            ++m.visits;
            box.add(z);block.add(z);
            torque+=turn[c];
            h=(h+turn[c]+4)&3;out[j]=byte_t(h);
            z=z+step[h];
        }
        assert(z==head+D&&h==heading);
        assert(torque==4*wind*(w.back()=='L'?-1:1));
        // A shorter eventual translation would repeat the cyclic sequence of
        // outgoing directions at a proper divisor of P.
        auto test=[&](int q){
            for(int j=q;j<P;++j)if(out[j]!=out[j-q])return;
            throw runtime_error("smaller positional generator for "+w);
        };
        int rem=P;
        for(int f=2;f<=rem/f;++f)if(rem%f==0){test(P/f);do{rem/=f;}while(rem%f==0);}
        if(rem>1)test(P/rem);
        int rays=0,touched=0,after=0,forced=0,nonzero=0,peak=0;
        long long tested=0;
        vector<Pt> extras;
        // Exactly one first point per D-equivalence class in this period.
        for(Pt start:occupied){
            bool first=true;
            for(Pt a=start-D;block.inside(a);a=a-D)if(M.get(a).visits){first=false;break;}
            if(!first)continue;
            ++rays;
            int W=0;
            for(Pt a=start;box.inside(a);a=a+D){
                const int b=B.get(a);
                const int k=M.get(a).visits;
                // At phase shift +P, the tape one D ahead must match.
                assert(b==(B.get(a+D)+M.get(a+D).visits)%n);
                ++tested;
                W+=k;
                if(k){M[a].left=W;++touched;}
                if(b){
                    ++nonzero;
                    if(W>lcp[b][0])++forced;
                    if(!k){M[a].left=W;extras.push_back(a);}
                }
            }
            after+=W;peak=max(peak,W);
        }
        assert(after==P && touched==(int)occupied.size());
        // Prefix mismatches before T using the period overlap, without reverse walking.
        int lp=-1,lh=-1,lc=-1;
        for(int i=0;i<(int)tail.size();++i){
            auto a=tail[i];
            int t=path-1+i;
            int j=i+P;
            Stop b=j<(int)tail.size()?tail[j]:Stop{head,heading,expected[0]};
            if(j>=(int)tail.size()){
                // Streaming through the final prefix / cycle overlap.
                int k=j-(int)tail.size();
                if(k==0) { z=head; h=heading; }
                else if(i==0) {
                    z=head;h=heading;
                    for(int r=0;r<k;++r){h=out[r];z=z+step[h];}
                }
                b={z,h,expected[k]};
                h=out[k];z=z+step[h];
            }
            bool bad=!(a.point+D==b.point);
            if(bad)lp=t;
            bad|=a.h!=b.h;
            if(bad)lh=t;
            bad|=a.colour!=b.colour;
            if(bad)lc=t;
        }
        assert(lp==path-1&&lh==pose-1&&lc==T-1);
        // Excluding the next departure changes constraints at just one site.
        Summary turns,reads;
        z=head;h=heading;
        Pt best{0,0};int dir=0;
        map<pair<int,int>,int> hist;
        for(int j=0;j<P;++j){
            if(forced<turns.low){best=z;dir=h;}
            turns.observe(j,forced);
            reads.observe(j,nonzero);
            if(P>100000&&P<40000000)++hist[{forced,nonzero}];
            int& W=M[z].left;
            auto& b=B[z];assert(W>0&&b==expected[j]);
            forced-=W>lcp[b][0];nonzero-=(b!=0);
            b=(b+1)%n;--W;
            forced+=W>lcp[b][0];nonzero+=(W>0&&b!=0);
            h=out[j];z=z+step[h];
        }
        assert(forced==turns.initial&&nonzero==reads.initial);
        for(auto entry:hist)profiles<<w<<","<<entry.first.first<<","<<entry.first.second<<","<<entry.second<<"\n";
        // Recover the actual phase-optimum colouring and export one witness.
        for(int j=P-1;j>=turns.first;--j){
            z=z-step[out[j]];
            ++M[z].left;
            B[z]=expected[j];
        }
        assert(z==best);
        Pt norm=D;
        for(int r=0;r<dir;++r)norm=ccw(norm);
        int mark=0,exact=0,unique=0;
        auto save=[&](Pt a){
            int needed=M[a].left,b=B[a];
            if(needed>0&&b!=0)++exact;
            int candidate=-1,options=0;
            for(int c=0;c<n;++c)if(needed<=lcp[b][c]){
                if(candidate<0)candidate=c;
                ++options;
            }
            assert(candidate>=0);
            if(!candidate)return;
            ++mark;unique+=options==1;
            Pt s=a-best;
            for(int r=0;r<dir;++r)s=ccw(s);
            seeds<<w<<","<<s.x<<","<<s.y<<","<<candidate<<","<<options<<"\n";
        };
        for(Pt a:occupied)save(a);
        for(Pt a:extras)save(a);
        assert(mark==turns.low);
        table<<w<<","<<group<<","<<P<<","<<D.x<<","<<D.y<<","<<lp+1<<","<<lh+1<<","<<lc+1
             <<","<<torque/4<<","<<rays<<","<<peak<<","<<tested<<","<<occupied.size()
             <<","<<turns.initial<<","<<turns.low<<","<<turns.high<<","<<turns.first
             <<","<<turns.howmany<<","<<reads.initial<<","<<reads.low<<","<<reads.high
             <<","<<reads.first<<","<<reads.howmany<<","<<unique<<","<<exact
             <<","<<best.x<<","<<best.y<<","<<dir<<","<<norm.x<<","<<norm.y<<"\n";
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 1;
    string sheet=argv[1], folder=argv[2];
    ifstream in(sheet+".in"), labels(sheet+".bin",ios::binary);
    ofstream results(folder+"/audit.csv"),seeds(folder+"/seeds.csv"),profiles(folder+"/giant-profiles.csv");
    assert(in&&labels&&results&&seeds&&profiles);
    results<<"word,group,period,dx,dy,path,pose,full,winding_literal,site_orbits,peak_visits,ray_checks,sites_in_period,turn_initial,turn_min,turn_max,turn_phase,turn_ties,read_initial,read_min,read_max,read_phase,read_ties,unique_colours_at_turn_min,exact_at_turn_phase,x,y,h,norm_dx,norm_dy\n";
    seeds<<"word,x,y,colour,choices\n";profiles<<"word,turn_required,read_required,phases\n";
    Case a;
    int count=0;
    while(in>>a.w>>a.P>>a.D.x>>a.D.y>>a.path>>a.pose>>a.T>>a.id>>a.wind>>a.group){
        if(!count||count%100==0||count==36||a.P>100000){cerr<<count<<" "<<a.w<<"\n";results.flush();seeds.flush();}
        a.audit(labels,results,seeds,profiles);++count;
    }
    assert(in.eof() && labels.peek()==EOF && results && seeds && profiles);
    cerr<<"All "<<count<<" replays and cyclic checks passed.\n";
}
