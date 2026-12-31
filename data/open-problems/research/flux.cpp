#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>

// Every checkpoint is a completed return to the origin facing north.
// Count crossings, through visits and distinct off-axis sites directly.
using Int = std::int64_t;
constexpr int B = 2048;
unsigned char board[2*B+1][2*B+1]{};
Int A[2*B+4]{}, through[2*B+4]{}, sites[2*B+4]{};
int main() {
    const int dx[4]{0,1,0,-1}, dy[4]{1,0,-1,0};
    int x=0,y=0,h=0,prev=0,r=0,top=0;
    Int m=0,threshold=128;
    std::cout<<"threshold,clock,sites,radius,odd,positive,negative,net,allowance\n";
    for (Int t=0; t<300000000 && threshold<=65536; ++t) {
        if (std::abs(x)>B || std::abs(y)>B) throw std::out_of_range("grid");
        if (r==0 && h==0 && m>=threshold) {
            Int odd=0,pos=0,neg=0,allowance=0,sum=0;
            for (int i=1;i<=top;i++) sum+=A[i];
            if (2*sum!=t) throw std::logic_error("crossing identity");
            for (int e=8;e<=top+1;e+=2) {
                const Int Y=e*(A[e-1]-A[e+1])-2*through[e-1];
                const Int value=(e-6)*Y;
                const Int cost=2*(sites[e-1]+sites[e]);
                if ((e-1)*A[e-1]-(e+3)*A[e+1]>Y+cost)
                    throw std::logic_error("shell bound");
                odd+=A[e-1];
                allowance+=(e-6)*cost;
                if (value>0) pos+=value; else neg-=value;
            }
            if (14*odd>pos-neg+allowance || allowance>2*m*m)
                throw std::logic_error("aggregate bound");
            std::cout<<threshold<<','<<t<<','<<m<<','<<top<<','<<odd<<','<<pos<<','<<neg
                     <<','<<(pos-neg)<<','<<allowance<<'\n';
            threshold*=2;
        }
        auto &c=board[x+B][y+B];
        if (!c) { ++m; if(x && y) ++sites[r]; }
        const int old=c%4;
        c=1+old;
        h=(h+(old<2?3:1))%4;
        int u=x+dx[h],v=y+dy[h],s=std::abs(u)+std::abs(v);
        if (s>r) ++A[s];
        if (x && y && s!=prev) ++through[r];
        x=u; y=v; prev=r; r=s;
        if(r>top) top=r;
    }
    return threshold<=65536;
}
