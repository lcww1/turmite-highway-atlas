// Count all departures without colour wrap. Given one prescribed aligned
// clock, print the maximum and the entire occupied part of the forward zone.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
#include <stdexcept>
using namespace std;
using I=int64_t;
constexpr int W=8192,R=W/2,O=R*W+R;
constexpr int D[]={W,1,-W,-1}, dx[]={0,1,0,-1},dy[]={1,0,-1,0};
constexpr int low[]={3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5};
void need(bool h){if(!h)throw runtime_error("range check");}
int main(){
    vector<I> g(size_t(W)*W);
    string w; I T;
    while(cin>>w>>T){
        need(w.find('R')!=string::npos&&w.size()<=1000000&&T>0&&T<1000000000000LL);
        const int n=w.size();
        vector<int> wait(n),seen;
        for(int k=2*n-1,d=0;k>=0;k--){
            d=w[k%n]=='R'?0:d+1;
            wait[k%n]=d;
        }
        int p=O,h=0,peak_cell=O;
        I t=0,peak=0,when=0,rights=0;
        while(t<T){
            need(p>=W&&p<W*(W-1)&&p%W!=0&&p%W!=W-1);
            int corners[4]={p,p+D[(h+3)%4],p+D[(h+3)%4]-D[h],p-D[h]};
            int gap=4*n;
            for(int i=0;i<4;i++)gap=min(gap,4*wait[g[corners[i]]%n]+i);
            const int moves=int(min(I(gap+1),T-t));
            for(int i=0;i<4;i++){
                int q=corners[i],v=(moves+3-i)/4;
                if(v&&!g[q])seen.push_back(q);
                g[q]+=v;
                if(v){
                    I stamp=t+4*(v-1)+i;
                    if(g[q]>peak||(g[q]==peak&&stamp<when)){
                        peak=g[q];peak_cell=q;when=stamp;
                    }
                }
            }
            t+=moves;
            if(moves==gap+1){
                p=corners[gap%4];h=(h+5-gap%4)%4;p+=D[h];++rights;
            }else{
                p=corners[moves%4];h=(h+4-moves%4)%4;
            }
        }
        cout<<T<<" "<<p%W-R<<" "<<p/W-R<<" "<<h<<" "<<rights<<" "<<peak<<" "<<when<<" "<<peak_cell%W-R<<" "<<peak_cell/W-R<<'\n';
        for(int q:seen){
            int x=q%W-p%W,y=q/W-p/W;
            int a=x*dx[h]+y*dy[h],b=x*dx[(h+3)%4]+y*dy[(h+3)%4];
            if(abs(b-a)<=6&&a>=low[b-a+6])cout<<a<<" "<<b<<" "<<g[q]<<'\n';
            g[q]=0;
        }
        cout<<"end"<<endl;
    }
}
