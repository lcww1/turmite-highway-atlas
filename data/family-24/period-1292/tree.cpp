// Exact unwrapped continuation tree. At rank k, branch once, after all forced moves.
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
#include <fstream>
#include <stdexcept>
#include <cstdint>
using namespace std;
constexpr int N=REF, C=(N-4)*(N-3)*(N-1), S=4096, O=S/2;
constexpr int step[]={S,1,-S,-1},low[]={3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5};
int g[S*S],target[C][13][11],cap,kmax,cut;
int turn[2048];
vector<int> logp;
uint64_t nodes,exhaust,timeout,hit,steps;
int latest,peak;
string w;
int entry(int p,int h){
 int u=step[h],v=step[(h+3)&3];
 auto z=[&](int a,int b){return g[p+a*u+b*v];};
 if(z(-3,-4)!=5*N-1)return -1;
 int a=4*N-6-z(-4,-3),b=4*N-5-z(-2,-5),c=N-2-z(3,-3);
 if(unsigned(a)>=N-4||unsigned(b)>=N-3||unsigned(c)>=N-1)return -1;
 int j=(a*(N-3)+b)*(N-1)+c;
 for(int r=0;r<13;r++)for(int x=low[r];x<5;x++)if(z(x,x+r-6)!=target[j][r][x+5])return -1;
 for(int r=0;r<13;r++)for(int x=5;;x++){
   int y=x+r-6,X=p%S+(h==1?x:h==3?-x:h==0?-y:y),Y=p/S+(h==0?x:h==2?-x:h==1?y:-y);
   if(unsigned(X)>=S||unsigned(Y)>=S)break;
   if(g[X+Y*S])return -1;
 }
 return j;
}
void dfs(int p,int h,int t,int k){
 int old=t;
 ++nodes;
 for(;;){
   if(t==cap){timeout++;cout<<"pending "<<w<<" "<<p%S-O<<" "<<p/S-O<<" "<<h<<"\n";break;}
   if((t&255)==0&&(p<272*S||p>=S*(S-272)||p%S<272||p%S>=S-272))throw runtime_error("outside grid");
   int z=g[p];
   if(z==N-2){
     int j=entry(p,h);
     if(j>=0){
       ++hit;
       cout<<"hit "<<w<<" "<<t<<" "<<j<<" "<<p%S-O<<" "<<p/S-O<<" "<<h<<"\n";break;
     }
   }
   if(z==k){
     if(k==kmax){++exhaust;latest=max(latest,t);break;}
     for(char ch: {'L','R'}){
        w.push_back(ch);turn[k]=ch=='R'?1:3;
        dfs(p,h,t,k+1);
        w.pop_back();
     }
     break;
   }
   ++g[p];logp[t++]=p;
   h=(h+turn[z])&3;p+=step[h];
 }
 steps+=t-old;
 while(t>old)--g[logp[--t]];
}
int main(int argc,char**argv){
 if(argc!=4)return 1;
 ifstream f(argv[1]);
 for(auto &d:target)for(auto&r:d)for(int&z:r)if(!(f>>z))return 2;
 cap=stoi(argv[2]);cut=stoi(argv[3]);
 if(cap<=0||cap>10000000||cut<0||cut>50)return 3;
 logp.resize(cap);
 while(cin>>w){
   kmax=w.size()+cut;
   if(kmax>=2048||w.find_first_not_of("LR")!=string::npos)return 4;
   for(int i=0;i<w.size();++i)turn[i]=w[i]=='R'?1:3;
   nodes=exhaust=timeout=steps=hit=latest=0;
   dfs(O*S+O,0,0,w.size());
   cout<<"tree "<<w<<" "<<nodes<<" "<<exhaust<<" "<<timeout<<" "<<hit<<" "<<latest<<" "<<steps<<endl;
 }
}
