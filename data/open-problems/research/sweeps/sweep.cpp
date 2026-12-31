// Replay from blank. North, east, south, west are 0,1,2,3.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using I = int64_t;
constexpr int dx[] = {0,1,0,-1}, dy[] = {1,0,-1,0};
void check(bool b) { if(!b) throw runtime_error("replay guard"); }
int main(int argc, char** argv) {
    check(argc==4);
    int id=stoi(argv[1]);
    check(id==1 || id==2);
    string w=id==1 ? "LLRLRRLLLRLLLLLLLLLRL" : "LLRLRRLLLRLLLLRRLLLRR";
    I end=stoll(argv[2]);
    string folder=argv[3];
    constexpr int R=40960;
    vector<vector<uint8_t>> board(2*R);
    ofstream out(folder+"/events"+to_string(id)+".csv");
    check(out.good());
    out<<"t,area,x,y,h,prior,distance,begin\n";
    int x=0,y=0,h=0,ex[4]={},prior=-1,dist=0;
    I area=1,start=0;
    ifstream pre(folder+"/prefix"+to_string(id)+".txt");
    string head[2];
    check(bool(pre>>head[0]>>head[1]));
    const string core="AABDBBCBDDDCAACC";
    ofstream score(folder+"/score"+to_string(id)+".csv");
    score<<"n,start,end,blocks,left,right,old_row,lower_row,topL,topR,belowL,belowR\n";
    int sign=id==1?1:-1;
    int current=0,blocks=0,maxold=-1,maxlow=-1,prevN=0;
    I clock=0;
    int left=0,right=0;
    int edge[4]={};
    bool record=false;
    board[R].resize(2*R);
    for(I t=1;t<=end;t++) {
        auto& c=board[y+R][x+R];
        int old=c==0 ? 0 : c-1;
        c=old==20 ? 1 : old+2;
        if(record){
            const auto& pr=head[current%2];
            auto u=size_t(t-1-clock);
            if (u >= pr.size()+16*blocks+1 ||
                'A'+old!=(u < pr.size() ? pr[u] : core[(u-pr.size())%16])){
                cerr<<"Mismatch at "<<current<<" offset "<<u<<" step "<<t<<" old "<<old<<endl;
                return 2;
            }
        }else if(prevN && sign*y>=prevN-1){
            int z=sign*x;
            if(z>=left && z<=right){
                int idx=2*(prevN-sign*y)+(z-left>right-z);
                check(idx>=0 && idx<4);
                ++edge[idx];
            }
            int dep=min(z-left,right-z);
            if(sign*y==prevN)maxold=max(maxold,dep);
            if(sign*y==prevN-1)maxlow=max(maxlow,dep);
        }
        h=(h+(w[old]=='L'?3:1))&3;
        x+=dx[h]; y+=dy[h];
        check(abs(x)<R && abs(y)<R);
        if(board[y+R].empty()) board[y+R].resize(2*R);
        area+=board[y+R][x+R]==0;
        int reach=x*dx[h]+y*dy[h];
        if(reach>ex[h]) {
            check(reach==ex[h]+1);
            ex[h]=reach;
            out<<t<<','<<area<<','<<x<<','<<y<<','<<h<<','<<prior<<','<<dist<<','<<start<<'\n';
            if(record) {
                check(h==(id==1?3:1) && sign*x==left-1 && sign*y==current);
                check(t-clock==I(head[current%2].size())+16*blocks+1);
                score<<current<<','<<clock<<','<<t<<','<<blocks<<','<<left<<','<<right<<','<<maxold<<','<<maxlow;
                for(auto& a:edge){score<<','<<a; a=0;}
                score<<'\n';
                maxold=maxlow=-1;
                prevN=current;
            }
            prior=h; dist=reach; start=t;
            record=(id==1 ? h==0 : h==2) && dist>=400;
            if(record){
                current=dist; clock=t; blocks=dist/2-(1==id?1:30);
                left=id==1?-dist:86-dist;right=id==1?dist:dist+20;
                check(sign*x==right && sign*y==dist);
                check((id==1?-ex[3]:-ex[1])==left && (id==1?ex[1]:ex[3])==right);
            }
        }
    }
    score.close(); check(score.good());
    out.close();
    check(out.good());
    cout<<id<<" "<<end<<" "<<x<<" "<<y<<" "<<h<<" "<<area<<endl;
}
