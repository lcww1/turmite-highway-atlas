// One billion moves of the exact 17-letter word or its numbered mirror.
// The raw bytes are scratch. Reversing the recorded suffix yields candidate onsets.
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
using namespace std;
const int P=320374420, N=1000000000;
const int E[]={0,1,0,-1},U[]={1,0,-1,0};
struct Tile {uint8_t cell[4096]{};};
struct Ant {int x=0,y=0,h=0;};
int main(int argc,char**argv){
    assert(argc==4);
    bool flip=stoi(argv[1])!=0;
    string w="LLRLRRLRRRLLLLLLL";
    if(flip)for(auto& c:w)c=c=='L'?'R':'L';
    vector<unique_ptr<Tile>> tiles(2048*2048);
    vector<uint8_t> old(N);
    ofstream clocks(string(argv[3])+"-checkpoints.csv");
    clocks<<"clock,x,y,heading,west,east,south,north\n";
    int a=0,b=0,c=0,d=0,turn[17]{};
    for(int j=0;j<17;++j)turn[j]=w[j]=='L'?3:1;
    Ant ant,base;
    int nt=0;
    for(int i=0;i<N;++i){
        if(i==N-P)base=ant;
        unsigned ux=ant.x+65536,uy=ant.y+65536;
        assert((ux|uy)<131072);
        auto& tile=tiles[(ux>>6)+2048*(uy>>6)];
        if(!tile){assert(++nt<500000);tile.reset(new Tile);}
        auto& r=tile->cell[(ant.x&63)+64*(ant.y&63)];
        old[i]=r;
        ant.h=(ant.h+turn[r])&3;
        r=(r==16)?0:r+1;
        ant.x+=E[ant.h];ant.y+=U[ant.h];
        a=min(a,ant.x);b=max(b,ant.x);c=min(c,ant.y);d=max(d,ant.y);
        if((i+1)%10000000==0||i+1==N-P)clocks<<i+1<<","<<ant.x<<","<<ant.y<<","<<ant.h<<","<<a<<","<<b<<","<<c<<","<<d<<"\n";
    }
    ofstream f(argv[2],ios::binary);
    assert(clocks&&f);
    f.write((char*)old.data(),N);f.close();assert(f);
    int dx=ant.x-base.x,dy=ant.y-base.y;
    cerr<<N<<" final "<<ant.x<<" "<<ant.y<<" "<<ant.h<<" displacement "<<dx<<" "<<dy<<" tiles "<<nt<<"\n";
    assert(abs(dx)==19320&&abs(dy)==19320&&ant.h==base.h);
    int path=-1,pose=-1,full=-1;
    auto undo=[&](Ant& p,int i){
        p.x-=E[p.h];p.y-=U[p.h];p.h=(p.h+4-turn[old[i]])&3;
    };
    for(int i=N-P-1;i>=0;--i){
        undo(base,i);undo(ant,i+P);
        bool xy=base.x+dx==ant.x&&base.y+dy==ant.y;
        bool ori=xy&&base.h==ant.h;
        if(full==-1&&(!ori||old[i]!=old[i+P]))full=i+1;
        if(pose==-1&&!ori)pose=i+1;
        if(!xy){path=i+1;break;}
    }
    assert(path>0&&pose>=path&&full>=pose);
    cerr<<w<<" candidate "<<path<<" "<<pose<<" "<<full<<"\n";
    ofstream meta(string(argv[3])+"-candidate.txt");
    meta<<w<<" "<<P<<" "<<dx<<" "<<dy<<" "<<path<<" "<<pose<<" "<<full<<" "<<base.x<<" "<<base.y<<" "<<base.h<<"\n";
    assert(meta);
}
