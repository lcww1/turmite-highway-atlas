// Replay full blank prefixes in local coordinates. Input fields are
// reference, word, entrance clock, phase index, x, y and heading (NESW).
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
#include <stdexcept>
using namespace std;
int main(){
    int n,t,id,X,Y,H;
    const int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
    const int side=2048;
    string w;
    vector<int> g(side*side);
    vector<int> touched;
    map<array<int,6>,string> recent;
    ios::sync_with_stdio(false);cin.tie(nullptr);
    while(cin>>n>>w>>t>>id>>X>>Y>>H){
        auto &prefix=recent[{n,t,id,X,Y,H}];
        int peak=0,first=-1,contact=-1;
        const int lo[]={3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5};
        int nj=0,ej=0,wj=0,njL=0,njR=0,fromEast=0,extra=0;
        if(!prefix.empty()){
            bool ok=true;
            for(size_t k=0;k<prefix.size();++k)if(w[k%w.size()]!=prefix[k]){ok=false;break;}
            if(ok) continue;
        }
        cout<<n<<" "<<w<<" "<<t<<" "<<id<<" "<<X<<" "<<Y<<" "<<H<<" ";
        int a=id/(n-1)/(n-3),b=(id/(n-1))%(n-3),c=id%(n-1);
        int u=dx[H],v=dy[H];
        if(c==n-2){
            X+=u-v;Y+=v+u;
            t+=28*(n-2)+66+8*(a+b+c);
        }
        int x=-u*X-v*Y, y=v*X-u*Y, h=(5-H)%4;
        auto index=[](int x,int y){
            if(abs(x)>=side/2||abs(y)>=side/2)throw runtime_error("larger grid required");
            return x+side/2+side*(y+side/2);
        };
        int S[2]={},L[2]={},W[2]={},R[2]={};
        for(int i=0;i<t-12*n+21;i++){
            if(first<0&&abs(y-x)<=6&&x>=lo[y-x+6]){first=peak;contact=i;}
            int z=index(x,y);
            if(g[z]==0)touched.push_back(z);
            int r=w[g[z]++%w.size()]=='R';
            peak=max(peak,g[z]);
            if(x==1&&y==-5){
                ej+=h==1;wj+=h==3;
                njL+=h==1&&!r;njR+=h==3&&r;
            }
            if(x==1&&y==-4&&h==0)nj++;
            if(x==2&&y==-4&&h==3)fromEast++;
            if(x==0&&y==-5&&h==0)extra++;
            if((x==0||x==1)&&y==x-5){
                if(h%2)throw runtime_error("alignment");
                S[x]+=(h==2);
                R[x]+=(h==2&&r);
                L[x]+=(h==0&&r);
            }
            if(h==3&&(x==-1||x==0)&&y==x-4)W[x+1]++;
            h=(h+(r?1:3))%4;
            x+=dx[h];y+=dy[h];
        }
        if(x!=2||y!=-3||h!=0)throw runtime_error("incorrect endpoint");
        prefix.clear();for(int k=0;k<peak;k++)prefix+=w[k%w.size()];
        cout<<peak<<" ";
        for(int j=0;j<2;j++)
            cout<<W[j]<<' '<<g[index(j,j-5)]<<' '<<g[index(j+1,j-5)]<<' '<<S[j]<<' '<<R[j]<<' '<<L[j]<<' ';
        cout<<first<<" "<<contact<<" "<<nj<<" "<<ej<<" "<<wj<<" "<<njL<<" "<<njR<<" "<<fromEast<<" "<<extra<<'\n';
        for(int z:touched)g[z]=0;
        touched.clear();
    }
}
