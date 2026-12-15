// Literal 17-letter dynamics from three finite seeds. Record direct period
// obstructions, a remote site history, and the aggregate visits near each end.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int X[]={0,1,0,-1}, Y[]={1,0,-1,0};
constexpr int G=19320, LOW=-118,HIGH=1391;
int mod(int i,int m){return (i%m+m)%m;}
const string U="LLRLRRLRRRLLLLLLL";
struct Tiles{
    struct Tile{uint8_t cells[256][256]={};};
    vector<Tile*> tab;
    Tiles():tab(512*512,nullptr){}
    ~Tiles(){for(auto t:tab)delete t;}
    uint8_t &at(int x,int y){
        x+=65536;y+=65536;
        assert((x|y)>=0&&x<131072&&y<131072);
        auto &t=tab[(x>>8)+512*(y>>8)];
        if(!t)t=new Tile;
        return t->cells[x&255][y&255];
    }
};
struct Visit{int t,x,y,h,q,read;};
void remote(const vector<uint8_t> &lab,int t0,int x,int y,int h,const string& out,const string& work){
    int P=lab.size();
    vector<Visit> vv;
    vector<vector<int>> counts(HIGH-LOW+2,vector<int>(G));
    int qmax=-999;
    for(int t=0;t<P;++t){
        int k=x+y;
        assert(LOW<=k&&k<=HIGH+1);
        ++counts[k-LOW][mod(-x,G)];
        if(k==-95&&mod(-y,G)==6){
            int q=(-y-6)/G;
            vv.push_back({t,x,y,h,q,lab[t]});
            qmax=max(qmax,q);
        }
        h=mod(h+(U[lab[t]]=='L'?-1:1),4);
        x+=X[h];y+=Y[h];
    }
    ofstream rows(out+"/visits-classes.csv");
    rows<<"level,visits,classes,first_u,last_u,least_shift,first_positions\n";
    for(int k=LOW;k<=HIGH+1;++k){
        auto &a=counts[k-LOW];
        int mx=*max_element(a.begin(),a.end());
        assert(mx<=22);
        int d=1;
        while(d<G&&(G%d||!equal(a.begin(),a.end()-d,a.begin()+d)))++d;
        if(k>LOW+40&&k<HIGH-40&&mx<18)continue;
        for(int v=0;v<=mx;++v){
            int n=count(a.begin(),a.end(),v);
            if(!n)continue;
            rows<<k<<","<<v<<","<<n<<","<<find(a.begin(),a.end(),v)-a.begin()<<","
                <<G-1-(find(a.rbegin(),a.rend(),v)-a.rbegin())<<","<<d<<",";
            int shown=0;
            for(int i=0;i<d&&shown<12;++i)if(a[i]==v)rows<<(shown++?" ":"")<<i;
            rows<<"\n";
        }
    }
    assert(rows&&vv.size()==22);
    sort(vv.begin(),vv.end(),[](auto a,auto b){return a.q==b.q?a.t<b.t:a.q>b.q;});
    ofstream sites(out+"/obstruction.csv");
    sites<<"visit,site_x,site_y,physical_clock,phase,copy,base_x,base_y,heading,read,turn\n";
    ifstream raw(work+"/U-reads.bin",ios::binary);
    int64_t prev=-1;
    for(int i=0;i<22;++i){
        auto v=vv[i];
        int copy=qmax-v.q;
        int64_t t=t0+v.t+int64_t(copy)*P;
        assert(t>prev&&v.read==i%17&&t<1000000000);
        raw.seekg(t);
        assert(raw.get()==v.read);
        prev=t;
        int sx=v.x+copy*G,sy=v.y-copy*G;
        assert(sx+sy==-95&&-sy==6+G*qmax);
        sites<<i+1<<","<<sx<<","<<sy<<","<<t<<","<<v.t<<","<<copy<<","<<v.x<<","<<v.y<<","<<v.h<<","<<v.read<<","<<U[v.read]<<"\n";
    }
    assert(sites);
}
int main(int argc,char**argv){
    assert(argc==3);
    string work=argv[1],out=argv[2];
    ifstream cases(work+"/tracks.txt");
    ofstream periods(out+"/least.csv");
    periods<<"track,seed_size,phase,period,dx,dy,prime,lag,first_move,other_move,heading,other_heading\n";
    for(auto key:{"fifteen","sixteen","seventeen"}){
        string w;
        int p,phase,dx,dy,n,t0,x0,y0,h0;
        cases>>w>>p>>phase>>dx>>dy>>n>>t0>>x0>>y0>>h0;
        assert(cases&&w==U.substr(0,w.size()));
        ifstream labels(work+"/"+key+".bin",ios::binary);
        vector<uint8_t> lab(p),moves(p);
        labels.read(reinterpret_cast<char*>(lab.data()),p);
        assert(labels&&*max_element(lab.begin(),lab.end())<w.size());
        Tiles cell;
        for(int i=0;i<n;++i){
            int a,b,c,m;
            cases>>a>>b>>c>>m;
            assert(c>0&&c<15&&m>0&&c+m<=17&&!cell.at(a,b));
            cell.at(a,b)=c;
        }
        int x=0,y=0,h=0;
        for(int r=0;r<2;++r){
            for(int j=0;j<p;++j){
                uint8_t &z=cell.at(x,y);
                char turn=U[z];
                assert(turn==w[lab[(phase+j)%p]]);
                z=z==16?0:z+1;
                h=(h+(turn=='L'?3:1))&3;
                x+=X[h];y+=Y[h];
                if(!r)moves[j]=h;
                else assert(moves[j]==h);
            }
            assert(x==(r+1)*dx&&y==(r+1)*dy&&h==0);
        }
        int rest=p;
        for(int q=2;rest>1;++q)if(rest%q==0){
            int j=0,d=p/q;
            while(j<p&&moves[j]==moves[(j+d)%p])++j;
            assert(j<p);
            periods<<w<<","<<n<<","<<phase<<","<<p<<","<<dx<<","<<dy<<","<<q<<","<<d<<","<<j<<","<<(j+d)%p<<","<<int(moves[j])<<","<<int(moves[(j+d)%p])<<"\n";
            while(rest%q==0)rest/=q;
        }
        cerr<<"Checked seeded 17, source "<<w<<", two copies of "<<p<<" and all prime quotients.\n";
        if(w==U)remote(lab,t0,x0,y0,h0,out,work);
    }
    assert(cases&&periods);
}
