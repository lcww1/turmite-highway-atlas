// Exact long-period witness. Two immutable tapes replace a map of first visits.
// Compile with assertions enabled. Arguments: word period output-directory [witness].
#include "walker.hpp"
#include <fstream>
#include <cassert>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
static void rays(const std::string& w,int p,Step t,int dx,int dy,const Walker& a,const Walker& b){
    Walker path(w); path.advance(t);
    assert(a.pose.heading==b.pose.heading && shifted(a.pose.cell,dx,dy)==b.pose.cell);
    assert(dx || dy);
    for(int j=0;j<p;++j) {
        // Beyond the guarded allocation both tapes are blank and the ray
        // cannot return. Every step used to build either tape was in bounds.
        for(int z=path.pose.cell;z>=0;z=shifted(z,dx,dy))
            assert(a.at(z)==b.at(shifted(z,dx,dy)));
        path.advance(1);
    }
    assert(path.pose.cell==b.pose.cell && path.pose.heading==b.pose.heading);
}
int main(int argc,char** argv){
    assert(argc==4 || argc==5);
    std::string w=argv[1],dir=argv[3];
    int p=std::stoi(argv[2]);
    assert(p>0 && p<=40000000 && (w.size()==15 || w.size()==16));
    Step witness=argc==5 ? std::stoll(argv[4]) : 2LL*p;
    assert(witness>=p && witness<=500000000);
    Walker a(w),b(w); a.advance(witness); b.advance(witness+p);
    int dx=x(b.pose.cell)-x(a.pose.cell),dy=y(b.pose.cell)-y(a.pose.cell);
    rays(w,p,witness,dx,dy,a,b);
    Step path=0,pose=0,full=0,t=witness;
    while(!path && t>0){
        a.undo(); b.undo(); --t;
        bool xy=shifted(a.pose.cell,dx,dy)==b.pose.cell;
        bool facing=xy && a.pose.heading==b.pose.heading;
        if (!full && (!facing || a.sample().read!=b.sample().read)) full=t+1;
        if (!pose && !facing) pose=t+1;
        if (!xy) path=t+1;
    }
    assert(path && path<=pose && pose<=full && full<=witness);
    std::cout<<w<<" "<<p<<" "<<dx<<" "<<dy<<" "<<path<<" "<<pose<<" "<<full<<" "<<witness
             <<" "<<x(a.pose.cell)<<" "<<y(a.pose.cell)<<" "<<a.pose.heading;
    std::string reads,turns;
    while(t<full){reads.push_back(char(a.sample().read));a.advance(1);b.advance(1);++t;}
    rays(w,p,full,dx,dy,a,b);
    std::cout<<" "<<x(a.pose.cell)<<" "<<y(a.pose.cell)<<" "<<a.pose.heading;
    int net=0;
    for(int j=0;j<p;++j){
        auto u=a.sample();
        reads.push_back(char(u.read));
        turns.push_back(w[u.read]);
        net+=w[u.read]=='R'?1:-1;
        a.advance(1);
    }
    assert(net%4==0);
    // Any smaller period divides some p/q with q prime dividing p.
    int m=p;
    for(int q=2;q<=m;++q){
        if(m%q) continue;
        assert(turns.compare(0,p-p/q,turns,p/q,p-p/q)!=0);
        while(m%q==0)m/=q;
    }
    std::cout<<" "<<net/4<<"\n";
    std::ofstream f(dir+"/reads.bin",std::ios::binary);
    f.write(reads.data(),reads.size()); f.close();assert(f.good());
}
