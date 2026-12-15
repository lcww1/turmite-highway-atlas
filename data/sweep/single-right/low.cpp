// Computational proof witnesses independent of the Lean kernel builds.
// Unbounded by guard: fail whenever a head or corner could cross the window.
// North up, east positive. Each n has R only at index n-2.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using I = int64_t;
constexpr int W=8192,O=W/2,step[4]={W,1,-W,-1};
constexpr int dx[4]={0,1,0,-1},dy[4]={1,0,-1,0};
using Tape=vector<uint8_t>;
struct Head {int x=0,y=0,h=0; I t=0,r=0;};
void require(bool a,const char* msg){ if(!a) throw runtime_error(msg); }
int id(int x,int y){require(abs(x)<O && abs(y)<O,"outside board");return W*(O+y)+O+x;}
int at(const Head& s){return id(s.x,s.y);}
int zero(const Tape&a,int x,int y){return abs(x)<O && abs(y)<O ? a[id(x,y)]:0;}
void move(Tape&a,Head& s,int n){
 auto& c=a[at(s)];const int right=c==n-2;
 c=(c+1==n?0:c+1);s.h=(s.h+(right?1:3))&3;
 s.x+=dx[s.h];s.y+=dy[s.h];s.t++;s.r+=right;
}
// Replay A counts physical moves and advances true colours through complete L squares.
Head byClock(Tape&a,int n,I T){
 Head s;
 const int m=n-2;
 while(s.t<T){
  int k=at(s);
  require(abs(s.x)<O-2 && abs(s.y)<O-2,"clock guard");
  const int u=k+step[(s.h+3)&3],v=u-step[s.h],w=k-step[s.h];
  auto distance=[m](int c){return c>m?m+1:m-c;};
  int q=min(min(distance(a[k]),distance(a[u])),min(distance(a[v]),distance(a[w])));
  if(s.t+4*q+4>T){while(s.t<T)move(a,s,n);break;}
  auto rotate=[q,n](int c){int z=c+q;return z>=n?z-n:z;};
  a[k]=rotate(a[k]);a[u]=rotate(a[u]);a[v]=rotate(a[v]);a[w]=rotate(a[w]);
  s.t+=4*q;
  I prev=s.r;
  do{move(a,s,n);} while(s.r==prev);
 }
 return s;
}
// Replay B counts rights, uses an integer countdown and an independent linear address.
Head byRights(Tape&b,int n,I N){
 int k=O*W+O,h=0;
 I t=0;
 for(I r=0;;r++){
  require(k%W>0 && k%W<W-1 && k/W>0 && k/W<W-1,"countdown guard");
  int p[4];p[0]=k;p[1]=p[0]+step[(h+3)&3];p[2]=p[1]+step[(h+2)&3];p[3]=p[2]+step[(h+1)&3];
  int a=min(min(4*b[p[0]],4*b[p[1]]+1),min(4*b[p[2]]+2,4*b[p[3]]+3));
  for(int j=0;j<4;j++)b[p[j]]-=(a+3-j)/4;
  t+=a;k=p[a%4];h=(h+4-a%4)%4;
  require(b[k]==0,"no right");
  if(r==N)break;
  b[k]=n-1;h=(h+1)%4;k+=step[h];t++;
 }
 return {k%W-O,k/W-O,h,t,N};
}
struct Event{int x,y,h,c;I r;};
void undo(Tape&a,Head&s,int n){
 s.x-=dx[s.h];s.y-=dy[s.h];auto&c=a[at(s)];
 c=c?c-1:n-1;
 int right=c==n-2;
 s.h=(s.h+(right?3:1))&3;s.t--;s.r-=right;
}
void verify(int n,I T,I N,int x,int y,int h,int p,int ex,int ey,int family,string root){
 Tape a(W*W),b(W*W,n-2);
 Head s=byClock(a,n,T),s2=byRights(b,n,N);
 for(auto z:{s,s2})require(z.t==T && z.x==x && z.y==y && z.h==h && z.r==N,"wrong ledger entry");
 int x0=0,x1=0,y0=0,y1=0,nonzero=0;
 for(int k=0;k<W*W;k++){
  int val=b[k]==n-1?n-1:n-2-b[k];
  require(val==a[k],"whole board disagreement");
  if(val){nonzero++;x0=min(x0,k%W-O);x1=max(x1,k%W-O);y0=min(y0,k/W-O);y1=max(y1,k/W-O);}
  b[k]=val;
 }
 require(a[at(s)]==n-2,"wrong incoming read");
 set<pair<int,int>> turns;
 vector<int> headings;
 for(int i=0;i<p;i++){
  turns.emplace(s.x,s.y);headings.push_back(s.h);
  move(a,s,n);
 }
 require(s.x==x+ex && s.y==y+ey && s.h==h && s.t==T+p && s.r==N+2*family,"drift");
 // Reduced heading period would have to divide p by the gcd lemma.
 for(int d=1;d<p;d++)if(p%d==0){
  bool different=false;
  for(int j=d;j<p;j++) if(headings[j]!=headings[j-d]){different=true;break;}
  require(different,"smaller lag");
 }
 // Agreement in the whole forward region inductively translates every later period.
 int rays=0;
 require(ex && ey,"expected nonzero diagonal");
 for(auto [u,v]:turns){
  while(abs(u)<O && abs(v)<O){
   require(zero(b,u,v)==zero(a,u+ex,v+ey),"future disagreement");
   rays++;u+=ex;v+=ey;
  }
 }
 vector<Event> chain;I path=-1,pose=-1,full=-1;
 const I target=T+p;
 while(path<0){
  const auto c=a[at(s)];
  chain.push_back({s.x,s.y,s.h,c,s.r});
  if(s.t<=T){
   const auto& e=chain[chain.size()-1-p];
   bool bad=s.x+ex!=e.x||s.y+ey!=e.y;
   if(bad)path=s.t+1;
   if((bad || s.h!=e.h) && pose<0)pose=s.t+1;
   if((bad || s.h!=e.h || c!=e.c) && full<0)full=s.t+1;
   if(s.t==T) require(a==b,"inverse oracle disagreement");
  }
  if(s.t==0){if(path<0)path=0;if(pose<0)pose=0;if(full<0)full=0;break;}
  undo(a,s,n);
 }
 require(0<path && path<=pose && pose<=full && full<=T,"onsets");
 auto event=[&](I t){return chain.at(target-t);};
 ofstream file(root+"/"+to_string(n)+".csv");
 file<<"phase,x,y,incoming_heading,read\n";
 for(int j=0;j<p;j++){
   Event q=event(full+j);
   file<<j<<','<<q.x<<','<<q.y<<','<<q.h<<','<<q.c<<'\n';
 }
 file.close();require(file.good(),"trace output failure");
 ofstream past(root+"/boundary-"+to_string(n)+".csv");
 past<<"clock,x,y,h,read,completed_rights\n";
 for(I i=max(I(0),path-1);i<=full+p;i++){
  const auto q=event(i);
  past<<i<<','<<q.x<<','<<q.y<<','<<q.h<<','<<q.c<<','<<q.r<<'\n';
 }
 past.close();require(past.good(),"boundary output failure");
 cout<<n<<','<<T<<','<<N<<','<<x<<','<<y<<','<<h<<','<<p<<','<<ex<<','<<ey
     <<','<<path<<','<<pose<<','<<full<<','<<event(path).r<<','<<event(full).r<<','
     <<N-event(path).r<<','<<N-event(full).r<<','<<nonzero<<','<<x0<<','<<x1<<','<<y0<<','<<y1
     <<','<<turns.size()<<','<<rays<<endl;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int lo=atoi(argv[1]),hi=atoi(argv[2]);
 string line; getline(cin,line);
 cout<<"n,step,completed_rights,x,y,h,period,dx,dy,path,pose,full,path_rights,full_rights,at_most_to_path,at_most_to_full,nonzero,xmin,xmax,ymin,ymax,sites,ray_checks"<<endl;
 for(int i=7;i<=hi;i++){
  require(bool(getline(cin,line)),"missing row");replace(line.begin(),line.end(),',',' ');
  int n,f,x,y,h,a,b,c,d,e,g,p,ex,ey;I t,r;istringstream s(line);
  require(bool(s>>n>>f>>t>>r>>x>>y>>h>>a>>b>>c>>d>>e>>g>>p>>ex>>ey)&&i==n,"ledger");
  if(i>=lo)verify(n,t,r,x,y,h,p,ex,ey,f,argv[3]);
 }
}
