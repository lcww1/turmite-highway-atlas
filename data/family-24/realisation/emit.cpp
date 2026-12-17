// Proposals only. Run after the ledger supplies the required right count.
// Coordinate orientation is fixed. A row is printed as big-endian 60-bit
// limbs, five 12-bit columns each, low column first within the number.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
constexpr int dx[]={0,1,0,-1},dy[]={1,0,-1,0};
void require(bool ok){if(!ok){fputs("checkpoint failure\n",stderr);exit(1);}}
int main(int argc,char**argv){
  require(argc==7);
  const string rule=argv[2]; const int m=rule.size(),O=stoi(argv[3]),W=stoi(argv[4]);
  const long long count=stoll(argv[5]),stride=stoll(argv[6]);
  require(m>=3 && m<=4095 && W>O && O>0 && W<=20000 && count>0 && stride>0);
  vector<uint16_t> a(W*W,0);
  vector<int> wait(m);int next=0;
  for(int j=2*m-1;j>=0;--j){next=rule[j%m]=='R'?0:next+1;wait[j%m]=next;}
  int xmin=0,xmax=0;
  int x=0,y=0,h=0,bottom=-1,top=0;
  long long t=0;
  for(long long i=0;;++i){
    int bx=x-(h<2), by=y-(h==0||h==3);
    bottom=min(bottom,by); top=max(top,by+1);
    require(bx>=-O-1 && bx+1<W-O-1 && bottom>=-W/2 && top<W-W/2);
    xmin=min(xmin,bx);xmax=max(xmax,bx+1);
    if(i>0 && i<count && i%stride==0){
      auto path=string(argv[1])+"/"+to_string(i/stride)+".txt";
      FILE* f=fopen(path.c_str(),"w"); require(f!=nullptr);
      fprintf(f,"%d %d %d %lld %d %d\n",bx+O+1,by,h,t,top-bottom+1,by-bottom);
      for(int j=bottom;j<=top;++j){
        bool wrote=false;
        for(int r=5*((W-1)/5);r>=0;r-=5){
          uint64_t w=0;
          for(int k=4;k>=0;--k) w=(w<<12)|(r+k<W ? a[(j+W/2)*W+r+k] : 0);
          if(w || wrote || r==0){
            fprintf(f,"%s%llu",wrote?" ":"",(unsigned long long)w); wrote=true;
          }
        }
        fputc('\n',f);
      }
      require(fclose(f)==0);
    }
    array<uint16_t*,4> cells;
    int u=x,v=y;
    for(int j=0;j<4;++j){
      cells[j]=&a[(v+W/2)*W+u+O+1];
      u+=dx[(h+3-j)&3];v+=dy[(h+3-j)&3];
    }
    int w=0;
    for(int j=1;j<4;++j)if(wait[*cells[j]]<wait[*cells[w]])w=j;
    int q=wait[*cells[w]];
    for(int j=0;j<4;++j){
      require(wait[*cells[j]]>=q+(j<w));
      *cells[j]=(*cells[j]+q+(j<w))%m;
    }
    t+=4*q+w;
    for(int j=0;j<w;++j){h=(h+3)&3;x+=dx[h];y+=dy[h];}
    if(i==count)break;
    *cells[w]=(*cells[w]+1)%m;
    h=(h+1)&3; x+=dx[h];y+=dy[h];++t;
  }
  printf("%lld %d %d %d %d %d %d %d\n",t,x,y,h,bottom,top,xmin,xmax);
}
