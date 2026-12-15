// Given ordered crossings at two diagonal cuts, find legal finite transitions.
#include <string>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <cassert>
using namespace std;
struct Cut {int n,h;int x[48];};
Cut in[100000];
int best[1<<16][16],prefix[16];
int X[4]={0,1,0,-1};
string rule;
int span,L;
long long cap,steps;
Cut low,high;
struct Tape{
  int n,x[16],turn[16];
  int value=1;
  bool final()const{return value==prefix[n];}
  bool push(int u,int p){
    if(n>=L)return false;
    int j=n;
    while(j && x[j-1]>u){
      x[j]=x[j-1];turn[j]=turn[j-1];j--;
    }
    x[j]=u;turn[j]=p;n++;
    int r=0,pat=1,word=1;
    for(int i=0;i<n;i++){
      pat=2*pat+turn[i];word=2*word+turn[i];
      if(i+1==n||x[i]!=x[i+1]){
        r=best[pat][r];
        if(r>L){undo(j);return false;}
        pat=1;
      }
    }
    value=word;
    return true;
  }
  void undo(int j){
    --n;
    for(int k=j;k<n;k++){x[k]=x[k+1];turn[k]=turn[k+1];}
  }
} state[48];
struct Visit{int line,x,h,g;};
Visit buf[512];int pos;
int last[2];
void solve(int a,int b,int x,int h,int y,int offset){
  if(++steps>cap)return;
  if(a==low.n){
    if(b!=high.n)return;
    for(int z=0;z<2*span;z++)if(!state[z].final())return;
    cout<<last[0]<<" "<<last[1]<<" "<<offset<<" "<<pos;
    for(int j=0;j<span-1;j++){cout<<" |";
    for(int k=0;k<pos;k++){auto v=buf[k];if(v.line-(v.g>=2)==j)cout<<" "<<v.x<<" "<<v.g;}}
    cout<<"\n";
    return;
  }
  Tape& t=state[2*y+(x&1)];
  for(int p=0;p<2;p++){
     int g=(h+3+2*p)%4;
     int Y=y+(g<2?1:-1),A=a,B=b,D=offset,U=x+X[g],H=g;
     if(Y<0){
       if(x!=low.x[a+1]||g!=3-low.h)continue;
       A+=2;H=low.h;U=A<low.n?low.x[A]+X[H]:0;Y=0;
     }else if(Y>=span){
       if(!b)D=x;
       if(b==high.n||g!=high.h||x-D!=high.x[b])continue;
       H=3-high.h;U=high.x[b+1]+D+X[H];B+=2;Y=span-1;
     }
     int j=t.n,old=t.value;
     if(!t.push(x,p))continue;
     while(j && t.x[j]>x)j--;
     buf[pos++]={y,x,h,g};
     solve(A,B,U,H,Y,D);
     --pos;
     t.undo(j);t.value=old;
     if(steps>=cap)return;
  }
  return;
}
int main(int argc,char** argv){
  if(argc!=6)return 1;
  rule=argv[1];L=int(rule.size());assert(L<=15);
  span=stoi(argv[2]);assert(span>0&&span<=16);
  cap=stoll(argv[3]);int offset=stoi(argv[4]),limit=stoi(argv[5]);
  for(int i=0;i<=L;i++)for(int k=0;k<(2<<L);k++)best[k][i]=L+1;
  for(int i=0;i<=L;i++){
    for(int j=i;j<L;j++){
      int v=1;
      for(int k=j;k<L;k++){v=2*v+(rule[k]=='R');best[v][i]=min(k+1,best[v][i]);}
    }
  }
  prefix[0]=1;for(int i=0;i<L;i++)prefix[i+1]=2*prefix[i]+(rule[i]=='R');
  int n;cin>>n;assert(n>0&&n<100000);
  for(int i=0;i<n;i++){
    auto &t=in[i];cin>>t.n>>t.h;
    assert(0<=t.h&&t.h<=1&&0<t.n&&t.n<48&&t.n%2==0);
    for(int j=0;j<t.n;j++)cin>>t.x[j];
  }
  int tests;cin>>tests;assert(tests>0);
  int timeout=0,used=0;
  long long nodes=0;
  for(int q=0;q<tests;q++){
    int d,i,j;cin>>d>>i>>j;assert(cin&&0<=i&&i<n&&0<=j&&j<n);
    if(d<offset||d>limit)continue;
    low=in[i];high=in[j];last[0]=i;last[1]=j;steps=pos=0;
    solve(0,0,X[low.h],low.h,0,0);
    used++;nodes+=steps;timeout+=steps>=cap;
  }
  cout<<"summary "<<rule<<" "<<span<<" "<<used<<" "<<timeout<<" "<<nodes<<endl;
}
