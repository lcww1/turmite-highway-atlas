// Canonical shape and traversal for the two long diagonal walks. This uses
// the same keys as shape_geometry.py, keeping only distinct physical edges.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using Edge = array<int,3>;
static string rotation(const string& s) {
    int n=s.size(),i=0,j=1,k=0;
    while (i<n && j<n && k<n) {
        char a=s[(i+k)%n],b=s[(j+k)%n];
        if(a==b){++k;continue;}
        if(a>b){i+=k+1;if(i<=j)i=j+1;}
        else {j+=k+1;if(j<=i)j=i+1;}
        k=0;
    }
    int r=min(i,j);
    return s.substr(r)+s.substr(0,r);
}
static int mod(int u,int g){return (u%g+g)%g;}
static void unique_sorted(vector<Edge>& a){
    sort(a.begin(),a.end());
    a.erase(unique(a.begin(),a.end()),a.end());
}
// Choose the least cyclic shift of a sorted row by looking only at shifts
// still tied after earlier rows. All rows have shift-invariant size.
static void normalize(vector<Edge>& e,int period) {
    int low=e.front()[0];
    vector<int> shifts;
    for(int i=0;i<period;++i)shifts.push_back(i);
    for(size_t i=0;i<e.size() && shifts.size()>1;){
        size_t j=i+1;
        while(j<e.size() && e[j][0]==e[i][0])++j;
        vector<int> best,next;
        for(int shift:shifts){
            vector<int> row;
            for(size_t k=i;k<j;++k)row.push_back(2*mod(e[k][1]+shift,period)+e[k][2]);
            sort(row.begin(),row.end());
            if(next.empty() || row<best){best=row;next.clear();}
            if(row==best)next.push_back(shift);
        }
        shifts.swap(next);i=j;
    }
    for(auto& a:e){a[0]-=low;a[1]=mod(a[1]+shifts.front(),period);}
    sort(e.begin(),e.end());
}
int main(int argc,char** argv){
    assert(argc==2 || argc==3);
    string dir=argv[1],word;
    ifstream meta(dir+"/meta.txt");
    int p,dx,dy,path,pose,full,witness,px,py,ph,x0,y0,h0,wind;
    meta>>word>>p>>dx>>dy>>path>>pose>>full>>witness>>px>>py>>ph>>x0>>y0>>h0>>wind;
    assert(meta && (word.size()==15 || word.size()==16) && p>0 && p<=40000000 && abs(dx)==abs(dy) && dx);
    ifstream file(dir+"/reads.bin",ios::binary);
    file.seekg(full-path+1);
    string reads(p,' '),turns(p,' ');
    file.read(&reads[0],p);assert(file);
    int x=x0,y=y0,h=h0,xmin=x,xmax=x,ymin=y,ymax=y;
    const int ex[]={0,1,0,-1},ey[]={1,0,-1,0};
    bool csv=argc==3 && string(argv[2])=="--csv";
    if(csv)cout<<"phase,x,y,incoming_heading,read\n";
    for(int i=0;i<p;++i){
        int c=(unsigned char)reads[i];assert(c<(int)word.size());
        if(csv)cout<<i<<','<<x<<','<<y<<','<<h<<','<<c<<'\n';
        turns[i]=word[c];h=(h+(turns[i]=='L'?3:1))%4;x+=ex[h];y+=ey[h];
        xmin=min(x,xmin);xmax=max(x,xmax);ymin=min(y,ymin);ymax=max(y,ymax);
    }
    assert(x-x0==dx && y-y0==dy && h==h0);
    if(csv)return 0;
    string canon=rotation(turns),mirror=turns;
    for(char& c:mirror)c=c=='R'?'L':'R';
    canon=min(canon,rotation(mirror));
    ofstream(dir+"/canonical.txt")<<canon;
    int width=2*(xmax-xmin)+1,height=2*(ymax-ymin)+1;
    assert(int64_t(width)*height<500000000);
    vector<uint8_t> image(size_t(width)*height,0);
    auto index=[&](int a,int b){return size_t(2*ymax-b)*width+(a-2*xmin);};
    x=x0;y=y0;h=h0;
    for(char t:turns){
        h=(h+(t=='L'?3:1))%4;
        image[index(2*x,2*y)]=1;
        image[index(2*x+ex[h],2*y+ey[h])]=1;
        x+=ex[h];y+=ey[h];
    }
    image[index(2*x,2*y)]=1;
    ofstream raster(dir+"/raster.bin",ios::binary);
    raster.write((char*)image.data(),image.size());
    vector<Edge> edges;
    for(int Y=ymin;Y<=ymax;++Y)for(int X=xmin;X<=xmax;++X){
        if(X<xmax && image[index(2*X+1,2*Y)])edges.push_back({X,Y,1});
        if(Y<ymax && image[index(2*X,2*Y+1)])edges.push_back({X,Y,0});
    }
    int g=abs(dx),period=g;
    vector<Edge> best;
    for(int swap_axes=0;swap_axes<=1;++swap_axes)for(int sign:{1,-1}){
        vector<Edge> e;
        int sx=(dx>0?sign:-sign),sy=(dy>0?sign:-sign);
        for(auto [X,Y,H]:edges){
            int u=sx*X-(H && sx<0),v=sy*Y-(!H && sy<0);
            if(swap_axes){swap(u,v);H=1-H;}
            e.push_back({v-u,mod(v,g),H});
        }
        unique_sorted(e);
        if(best.empty()){
            for(int d=1;d<g;++d){
                if(g%d || e.size()%(g/d))continue;
                bool works=true;
                for(auto [u,v,f]:e)if(!binary_search(e.begin(),e.end(),Edge{u,(v+d)%g,f})){
                    works=false;break;
                }
                if(works){period=d;break;}
            }
        }
        if(period!=g){for(auto& a:e)a[1]%=period;unique_sorted(e);}
        normalize(e,period);
        if(best.empty() || e<best)best.swap(e);
    }
    ofstream out(dir+"/geometry.json");
    out<<'['<<period<<','<<period<<",[";bool comma=false;
    for(auto [u,v,f]:best){
        if(comma)out<<',';
        out<<'['<<u<<','<<v<<','<<f<<']';comma=true;
    }
    out<<"]]";out.close();assert(out);
    cout<<width<<' '<<height<<' '<<xmin<<' '<<ymax<<' '<<period<<' '<<best.size()<<'\n';
}
