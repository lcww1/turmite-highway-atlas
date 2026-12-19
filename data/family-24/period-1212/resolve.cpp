// A separate blank replay with unwrapped counts. For each unfinished prefix,
// certify a different primitive period by equality on all translated future rays.
#include <vector>
#include <iostream>
#include <algorithm>
#include <stdexcept>
#include <string>
using namespace std;
constexpr int S=4096,O=S/2,step[]={S,1,-S,-1};
int g[S*S];
struct Event{int p,h,z;};
void test(string w,int T){
 int p=O*S+O,h=0;
 vector<Event> a;
 for(int t=0;t<=T;++t){
   if(p/S<2||p/S>=S-2||p%S<2||p%S>=S-2)throw runtime_error("bounds");
   int z=g[p];
   if(z>=w.size()){
      cout<<"exhausted "<<w<<" "<<t<<endl;
      for(auto e:a)g[e.p]=0;
      return;
   }
   a.push_back({p,h,z});
   ++g[p];h=(h+(w[z]=='L'?3:1))&3;p+=step[h];
 }
 auto same=[&](int i,int j,int shift,int level){
    return a[i].p+shift==a[j].p && (level<1 || a[i].h==a[j].h) && (level<2||a[i].z==a[j].z);
 };
 auto time=[&](int P,int d,int level){
    int i=T-P;
    while(i>=0&&same(i,i+P,d,level))--i;
    return i+1;
 };
 for(int P=2;P<=5000;P+=2){
   int d=a[T].p-a[T-P].p;
   if(!d||time(P,d,2)>T-4*P)continue;
   int full=time(P,d,2),pose=time(P,d,1),path=time(P,d,0);
   int dx=a[T].p%S-a[T-P].p%S,dy=a[T].p/S-a[T-P].p/S;
   for(int b=1;b<P;b++)if(P%b==0){
      bool smaller=true;
      for(int k=0;k<P;k++)if(a[full+k].h!=a[full+k+b].h){smaller=false;break;}
      if(smaller){
         for(auto e:a)g[e.p]=0;
         cout<<"open "<<w<<endl;return;
      }
   }
   for(int i=T;i>=full+P;i--)--g[a[i].p];
   // At the boundary after the period. Recover counts before the period
   // by subtracting its multiplicities, including on overlapping rays.
   vector<int> keys;
   for(int k=full;k<full+P;k++)keys.push_back(a[k].p);
   sort(keys.begin(),keys.end());
   for(int i=full;i<full+P;i++){
      for(int z=a[i].p;z>=0;){
        int X=z%S+dx,Y=z/S+dy;
        int next=(unsigned(X)<S&&unsigned(Y)<S)?X+S*Y:-1;
        auto r=equal_range(keys.begin(),keys.end(),z);
        if(g[z]-int(r.second-r.first)!=(next<0?0:g[next])){
           // A repeated window can be transient. Continue the tree in this case.
           cerr<<"unprotected "<<w<<" "<<P<<" "<<full<<" "<<T<<endl;
           for(auto e:a)g[e.p]=0;
           cout<<"open "<<w<<endl;return;
        }
        z=next;
      }
   }
   cout<<"locked "<<w<<" "<<P<<" "<<dx<<" "<<dy<<" "<<path<<" "<<pose<<" "<<full<<endl;
   for(auto e:a)g[e.p]=0;
   return;
 }
 for(auto e:a)g[e.p]=0;
 cout<<"open "<<w<<endl;
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 string w;while(cin>>w)test(w,stoi(argv[1]));
}
