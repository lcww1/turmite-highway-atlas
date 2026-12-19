// Compare rules with the same reported entrance. All clocks are physical.
// Cells hold exact unreduced departure counts. The initial heading is north.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int S=1024,O=S/2,Q=O+S*O;
int step[4]={S,1,-S,-1};
int countA[S*S],countB[S*S],interiorVisits[S*S];
struct Event{int p,h,z;};
struct Walk{
    vector<Event> a;
    int* g;
    Walk(int* memory):g(memory){}
    void follow(string w,int t,int x,int y,int h){
        for(auto q:a)g[q.p]=0;
        a.clear();
        int p=Q,d=0;
        for(int i=0;i<t;i++){
            assert(p%S>1 && p%S<S-2 && p/S>1 && p/S<S-2);
            int z=g[p]++;
            a.push_back({p,d,z});
            d=(d+(w[z%w.size()]=='R'?1:3))%4;
            p+=step[d];
        }
        a.push_back({p,d,g[p]});
        assert(p==Q+x+y*S&&d==h);
    }
    int back(int t,int p) const{
        for(int j=t+1;j<int(a.size());j++)if(a[j].p==p)return j;
        return -1;
    }
};
bool segment(const Walk& a,int i,const Walk& b,int j,int n){
    for(int k=1;k<=n;k++)if(a.a[i+k].p!=b.a[j+k].p||a.a[i+k].h!=b.a[j+k].h)return false;
    return true;
}
int main(){
    ios::sync_with_stdio(false);
    string u,v;
    int left,right,T,x,y,h;
    Walk a(countA),b(countB);
    while(cin>>left>>right>>T>>x>>y>>h>>u>>v){
        a.follow(u,T,x,y,h);b.follow(v,T,x,y,h);
        bool same=true;
        for(auto q:a.a) if(countA[q.p]!=countB[q.p]){same=false;break;}
        // Both walks have exactly T departures, so no extra support is possible.
        int swaps=0,failed=-1,first=-1;
        for(int t=0;t<T;){
            if(a.a[t+1].h==b.a[t+1].h){t++;continue;}
            if(first<0)first=t;
            int p=a.a[t].p;
            assert(p==b.a[t].p&&a.a[t].z==b.a[t].z);
            int i=a.back(t,p),j=b.back(t,p);
            int end=i+j-t;
            if(i<0||j<0||end>=T||a.back(i,p)!=end||b.back(j,p)!=end||
               !segment(a,t,b,j,i-t)||!segment(a,i,b,t,j-t)||
               a.a[end+1].h!=b.a[end+1].h){failed=t;break;}
            // Count shared interior cells once. Check every rank shift.
            int shared=0;
            for(int k=t+1;k<i;k++)++interiorVisits[a.a[k].p];
            for(int k=i+1;k<end;k++){
                auto z=a.a[k],w=b.a[t+k-i];
                assert(z.z-w.z==abs(interiorVisits[z.p]));
                if(interiorVisits[z.p]>0){++shared;interiorVisits[z.p]*=-1;}
            }
            for(int k=t+1;k<i;k++)interiorVisits[a.a[k].p]=0;
            for(int k=i+1;k<end;k++)++interiorVisits[a.a[k].p];
            for(int k=t+1;k<i;k++)assert(b.a[j+k-t].z-a.a[k].z==interiorVisits[a.a[k].p]);
            for(int k=i+1;k<end;k++)interiorVisits[a.a[k].p]=0;
            cout<<"walk "<<left<<" "<<right<<" "<<t<<" "<<p%S-O<<" "<<p/S-O<<" "<<a.a[t].z<<" "<<i-t<<" "<<j-t<<" "<<shared<<" "<<end+1<<"\n";
            swaps++;t=end+1;
        }
        if(first<0)assert(same);
        if(failed<0&&first>=0)assert(same&&swaps>0);
        cout<<"pair "<<left<<" "<<right<<" "<<same<<" "<<first<<" "<<swaps<<" "<<failed<<"\n";
    }
}
