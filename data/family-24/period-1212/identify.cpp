// Reconstruct 21-right blocks independently from blank. No wrapped reads.
#include <cassert>
#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
using namespace std;
constexpr int N=4096;
int g[N*N],seen[N*N],dx[]={0,1,0,-1},dy[]={1,0,-1,0};
vector<int> plan(int n,int a,int b,int c){
 int m=n-2;
 return {0,5,1,1,4*m,4*a,4*a,1,2,8,4,4*(m-1),4*(m-1),2,4*m+1,6,0,4*(b+1),4*b,4*(c+1)+2,4*c};
}
int cell(int x,int y){assert(abs(x)<N/2&&abs(y)<N/2);return (y+N/2)*N+x+N/2;}
int main(){
 int n,T,P;string w;
 while(cin>>n>>w>>T>>P){
  assert(P==56*n-52);
  for(int j=0;j<4*n;j++) assert(w[j]==(j%n==n-2?'R':'L'));
  vector<int> touched,rights,X,Y,H;
  int x=0,y=0,h=0;
  for(int i=0;i<T+P;i++){
   int k=cell(x,y);if(g[k]==0)touched.push_back(k);
   assert(g[k]<int(w.size()));bool r=w[g[k]++]=='R';
   if(i>=T){if(r) rights.push_back(i-T);X.push_back(x);Y.push_back(y);H.push_back(h);}
   h=(h+(r?1:3))%4;x+=dx[h];y+=dy[h];
  }
  assert(rights.size()==42);
  vector<int> gaps;
  for(int j=0;j<42;j++)gaps.push_back((rights[(j+1)%42]+P-rights[j]-1)%P);
  int last=P,found=0;
  for(int i=41;i>=0;i--){
   auto at=[&](int j){return gaps[(i+j)%42];};
   if(at(0)||at(1)!=5||at(2)!=1||at(3)!=1) continue;
   int a=at(5)/4,b=at(18)/4,c=at(20)/4;
   if(a>n-2||b>n-4||c>n-6)continue;
   auto v=plan(n,a,b,c),u=plan(n,n-2-a,n-4-b,n-6-c);
   v.insert(v.end(),u.begin(),u.end());
   bool ok=true;for(int j=0;j<42;j++)ok&=v[j]==at(j);
   if(!ok)continue;
   int t=rights[i];
   while(last>t){last--;--g[cell(X[last],Y[last])];}
   // Expected earlier count at z is the sum over positive (2,2)-translates of z.
   int x0=X[t],y0=Y[t],r=(H[t]+1)%4;
   auto place=[&](int p,int q){return cell(x0+p*dx[(r+1)%4]+q*dx[r],y0+p*dy[(r+1)%4]+q*dy[r]);};
   auto front=[](int p,int q){return -4<=q-p&&q-p<=6&&((p>=0&&q>=0)||(p==-1&&q>=4));};
   x=y=0;h=3;
   for(int s:v)for(int j=0;j<=s;j++){
    for(int k=1;x-2*k>=-1;k++)if(front(x-2*k,y-2*k))seen[place(x-2*k,y-2*k)]++;
    h=(h+(j==0?1:3))%4;x+=dx[h];y+=dy[h];
   }
   assert(x==2&&y==2&&h==3);
   int errors=0;
   for(int k:touched){
    int d=k%N-N/2-x0,e=k/N-N/2-y0;
    int p=d*dx[(r+1)%4]+e*dy[(r+1)%4],q=d*dx[r]+e*dy[r];
    if(front(p,q)&&g[k]!=seen[k])errors++;
   }
   for(int p=-1;p<=6;p++)for(int q=p-4;q<=p+6;q++){
    int k=place(p,q);if(seen[k]&&g[k]!=seen[k])errors++;
    seen[k]=0;
   }
   if(found)cout<<' ';
   cout<<T+t<<' '<<x0<<' '<<y0<<' '<<H[t]<<' '<<a<<' '<<b<<' '<<c<<' '<<int(errors==0);
   found++;
  }
  assert(found==2);cout<<'\n';
  for(int k:touched)g[k]=0;
 }
}
