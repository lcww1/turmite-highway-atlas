// Independent blank replays to recover literal cycles where the coverage
// register carries just a turn stream, or an external certificate.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
#include <string>
using namespace std;
constexpr int X[]={0,1,0,-1},Y[]={1,0,-1,0};
struct Grid{
    struct Tile{unsigned char v[65536]={};};
    vector<Tile*> a;
    Grid():a(1024*1024){}
    ~Grid(){for(auto t:a)delete t;}
    unsigned char &at(int x,int y){
        x+=131072;y+=131072;
        assert(x>=0&&y>=0&&x<262144&&y<262144);
        auto &p=a[(x>>8)+1024*(y>>8)];
        if(!p)p=new Tile;
        return p->v[(x&255)+256*(y&255)];
    }
};
int main(){
    string w;
    int p,dx,dy,stamp,nr=0,ok=0;
    while(cin>>w>>p>>dx>>dy>>stamp){
        if(++nr%50==0)cerr<<nr<<" "<<w<<"\n";
        assert(p>0&&(dx||dy));
        Grid g;
        int n=w.size(),x=0,y=0,h=0,x0=0,y0=0,h0=0;
        int xl=0,xr=0,yl=0,yr=0;
        map<pair<int,int>,int> hits;
        string labels;
        int t0=stamp+3*p;
        for(int t=0;t<t0+p;++t){
            auto &c=g.at(x,y);
            if(t>=t0){
                if(t==t0){x0=x;y0=y;h0=h;}
                ++hits[{x,y}];
                labels+=char('a'+c);
            }
            h=(h+(w[c]=='L'?3:1))&3;
            c=(c+1==n?0:c+1);
            x+=X[h];y+=Y[h];
            xl=min(xl,x);xr=max(xr,x);yl=min(yl,y);yr=max(yr,y);
        }
        bool pass=(x==x0+dx&&y==y0+dy&&h==h0);
        if(!pass){cerr<<"Pose failure "<<w<<" "<<dx<<","<<dy<<" observed "<<x-x0<<","<<y-y0<<"\n";continue;}
        for(auto &[z,v]:hits){
            auto [a,b]=z;
            for(;a>=xl&&a<=xr&&b>=yl&&b<=yr;a+=dx,b+=dy){
                auto iter=hits.find({a,b});
                int m=iter==hits.end()?0:iter->second;
                pass&=(g.at(a,b)+n-(m%n))%n==g.at(a+dx,b+dy);
            }
        }
        if(!pass){cerr<<"Ray failure "<<w<<"\n";continue;}
        ++ok;
        cout<<w<<" "<<t0<<" "<<labels<<"\n";
    }
    cerr<<ok<<" / "<<nr<<" passed\n";
    assert(cin.eof()&&ok==nr);
}
