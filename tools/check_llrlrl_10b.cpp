// Literal ten billion transitions. No cycle skipping, hashing, eviction, or replay shortcuts.
// Above y=1023, use an oblique storage strip. Every coordinate is checked before access.
// c++ -std=c++17 -O3 tools/check_llrlrl_10b.cpp -o /tmp/ten && /tmp/ten
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
using namespace std;
using Byte=unsigned char;
constexpr int Radius=2048, Ylimit=81500000, Width=17, Start=1024;
constexpr long long Onset=1076356750LL, End=10000000000LL;
Byte square[2*Radius][2*Radius];
Byte strip[Ylimit-Start][Width];
static_assert(sizeof(strip) < 1500000000);
inline Byte& cell(int x, int y) {
   if(y>=Start){
      const int w=x+y+118;
      if(y>=Ylimit || w<0 || w>=Width) {fprintf(stderr,"bounds strip %d %d %d\n",x,y,w); exit(2);}
      return strip[y-Start][w];
   }
   if(y < -Radius || x < -Radius || x>=Radius) {fprintf(stderr,"bounds square %d %d\n",x,y);exit(4);}
   return square[y+Radius][x+Radius];
}
int main(){
  int x=0,y=0,d=0;
  constexpr int dx[]={0,-1,0,1},dy[]={1,0,-1,0};
  constexpr int turn[]={1,1,3,1,3,1};
  constexpr Byte next[]={1,2,3,4,5,0};
  Byte trace[220]={};
  int k=0;
  for(long long t=0;t<End;t++){
     Byte& b=cell(x,y);
     int c=b;
     if(t>=Onset){
        if(t<Onset+220) trace[k]=c;
        else if(trace[k]!=c) {fprintf(stderr,"trace fail %lld %d %d %d %d %d\n",t,k,c,trace[k],x,y); exit(3);}
        if(++k==220)k=0;
     }
     b=next[c];
     d=(d+turn[c])%4;
     x+=dx[d];y+=dy[d];
     if((t & 1073741823)==0)fprintf(stderr,"%lld pos=(%d,%d)\n",t+1,x,y);
  }
  if(x!=-81124738 || y!=81124630 || k!=170 || d!=0 || cell(x,y)!=3 || trace[k]!=3)
     {fprintf(stderr,"cutoff mismatch\n");return 5;}
  long long counts[6]={};
  for(const auto& line:square)for(auto v:line)++counts[v];
  for(const auto& line:strip)for(auto v:line)++counts[v];
  const long long expected[]={0,284290444,203170638,243654817,281919,284290263};
  for(int i=1;i<=5;i++) if(counts[i]!=expected[i])
      {fprintf(stderr,"colour totals mismatch\n");return 6;}
  printf("After %lld direct transitions t=%lld position (%d,%d), %c reads %u, phase %d, all trace comparisons passed.\n",End,End,x,y,"NWSE"[d],(unsigned)cell(x,y),k);
  printf("Nonzero colours 1 to 5: %lld %lld %lld %lld %lld, total %lld\n",counts[1],counts[2],counts[3],counts[4],counts[5],counts[1]+counts[2]+counts[3]+counts[4]+counts[5]);
}
