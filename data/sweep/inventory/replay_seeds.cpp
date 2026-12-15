// Fresh checker for exported minimal seeds. Direct simulation and a separate
// raw-count proof that the two common giant seeds use only the first 17 turns.
#include <array>
#include <iostream>
#include <vector>
#include <fstream>
#include <string>
#include <cstdint>
#include <cassert>
#include <algorithm>
using namespace std;
constexpr int X[4]={0,1,0,-1},Y[4]={1,0,-1,0};
const string U="LLRLRRLRRRLLLLLLL";
struct Entry{int x,y,c,needed;};
struct Rectangle{
    int x0=0,y0=0,x1=0,y1=0;
    void add(int x,int y){x0=min(x0,x);x1=max(x1,x);y0=min(y0,y);y1=max(y1,y);}
    bool has(int x,int y)const{return x0<=x&&x<=x1&&y0<=y&&y<=y1;}
    size_t at(int x,int y)const{
        assert(has(x,y));
        return x-x0+size_t(y-y0)*(x1-x0+1);
    }
    size_t area()const{return size_t(y1-y0+1)*(x1-x0+1);}
};
struct Ray {
    uint32_t moves=0;
    uint8_t n=0,colour=0;
};
struct Check {
    string target;
    int p,phase,dx,dy;
    vector<Entry> seed;
    vector<int> turn;
    Rectangle box;
    void prepare(const vector<uint8_t>& raw) {
        assert(p==(int)raw.size());
        turn.resize(p);
        int x=0,y=0,h=0;
        for(int i=0;i<p;++i){
            int t=(i+phase)%p;
            turn[i]=target[raw[t]]=='R'?1:3;
            h=(h+turn[i])&3;
            x+=X[h];y+=Y[h];
            box.add(x,y);
        }
        assert(h==0&&x==dx&&y==dy);
        for(auto e:seed)box.add(e.x,e.y);
    }
    void play(string rule){
        Rectangle bounds=box;
        bounds.add(box.x0+dx,box.y0+dy);
        bounds.add(box.x1+dx,box.y1+dy);
        assert(bounds.area()<size_t(750000000));
        vector<uint8_t> grid(bounds.area(),0);
        for(auto e:seed){
            auto &c=grid[bounds.at(e.x,e.y)];
            assert(c==0&&e.c>0&&e.c<(int)rule.size());
            c=e.c;
        }
        int x=0,y=0,h=0;
        for(int block=1;block<=2;++block){
            for(int j=0;j<p;++j){
                auto& c=grid[bounds.at(x,y)];
                int t=rule[c]=='R'?1:3;
                assert(t==turn[j]);
                c=c+1==int(rule.size())?0:c+1;
                h=(h+t)&3;
                x+=X[h];y+=Y[h];
            }
            assert(x==dx*block&&y==dy*block&&h==0);
        }
    }
    void common_proof(ostream& log){
        assert(box.area()*sizeof(Ray)<size_t(1800000000));
        vector<Ray> board(box.area());
        for(auto e:seed)board[box.at(e.x,e.y)].colour=e.c;
        int x=0,y=0,h=0,marked=0;
        uint32_t bits=0;
        for(int i=0;i<17;++i)if(U[i]=='R')bits|=1u<<i;
        for(int j=0;j<p;++j){
            auto &r=board[box.at(x,y)];
            assert(r.n<17);
            r.moves|=uint32_t(turn[j]==1)<<r.n;
            ++r.n;
            h=(h+turn[j])&3;
            x+=X[h];y+=Y[h];
        }
        int peak=0,maxcolour=0,checked_sites=0,changed_at=0;
        int64_t tests=0;
        for(auto e:seed){
            int need=0;
            for(x=e.x,y=e.y;box.has(x,y);x-=dx,y-=dy)need+=board[box.at(x,y)].n;
            assert(need>0&&need==e.needed&&need+e.c<=17);
            int mask=(1<<need)-1;
            assert((bits&mask)!=((bits>>e.c)&mask));
            maxcolour=max(maxcolour,e.c);++marked;
        }
        for(y=box.y0;y<=box.y1;++y)for(x=box.x0;x<=box.x1;++x){
            auto r=board[box.at(x,y)];
            if(!r.n)continue;
            ++checked_sites;
            int sum=0,px=x,py=y;
            for(;;){
                bool inside=box.has(px,py);
                auto s=inside?board[box.at(px,py)]:Ray{};
                if(px!=x||py!=y)sum+=s.n;
                int index=s.colour+sum;
                int limit=index+r.n;
                assert(limit<=17);
                assert(((bits>>index)&((1u<<r.n)-1))==r.moves);
                peak=max(peak,limit);++tests;
                if(!inside)break;
                px+=dx;py+=dy;
            }
            // Beyond this point both the initial seed and generator are empty.
            if(sum+r.n==17)++changed_at;
        }
        assert(peak==17&&changed_at>0);
        log<<target<<","<<phase<<","<<p<<","<<dx<<","<<dy<<","<<marked<<","<<maxcolour
           <<","<<peak<<","<<checked_sites<<","<<tests<<","<<changed_at<<"\n";
    }
};
int main(int argc,char**argv){
    assert(argc==4);
    string d=argv[1];
    ifstream stream(argv[2]),labels(d+".bin",ios::binary);
    ofstream log(argv[3]);
    assert(stream&&labels&&log);
    log<<"target,phase,period,norm_dx,norm_dy,nonzero_sites,maximum_colour,maximum_index_plus_one,generator_sites,checks_of_site_and_shift,sites_witnessing_17\n";
    int count=0,num=0;
    string word;int P;
    while(stream>>word>>P){
        vector<uint8_t> raw(P);
        labels.read((char*)raw.data(),P);
        assert(labels.gcount()==P);
        bool giant=word==U.substr(0,15)||word==U.substr(0,16);
        for(int common=0;common<=int(giant);++common){
            int marks;
            Check c;
            c.target=word;c.p=P;
            stream>>c.phase>>c.dx>>c.dy>>marks;
            assert(marks>0&&c.phase>=0&&c.phase<P);
            c.seed.resize(marks);
            for(auto& s:c.seed)stream>>s.x>>s.y>>s.c>>s.needed;
            assert(stream);
            c.prepare(raw);
            if(!common)c.play(word);
            else{
                c.play(U.substr(0,15));
                c.play(U.substr(0,16));
                c.play(U);
                c.common_proof(log);
                ++num;
            }
        }
        ++count;
    }
    assert(stream.eof()&&labels.peek()==EOF&&num==1);
    cout<<"Verified "<<count<<" minimal witnesses for two physical periods and one giant for every future move.\n";
}
