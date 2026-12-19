// Finite, non-wrapping prefixes. Stop at the first exact target or unknown turn.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <string>
#include <stdexcept>
#include <unordered_map>
using namespace std;
#ifndef REF
#define REF 7
#endif
constexpr int nref=REF, classes=(REF-4)*(REF-3)*(REF-1);
static_assert(REF>=5);
using LL=long long;
constexpr LL W=1000000007;
constexpr LL delta[4]={W,1,-W,-1};
constexpr int low[]={3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5};
int expected[classes][13][11];
int main(int argc,char**argv){
    if(argc!=3)return 1;
    ifstream f(argv[1]);
    for(auto &d:expected)for(auto &r:d)for(auto &q:r)if(!(f>>q))return 1;
    int limit=stoi(argv[2]);
    if(limit<=0||limit>100000000)return 2;
    string w;
    int tested=0;
    while(cin>>w){
        ++tested;
        unordered_map<LL,int> g;
        int h=0,x=0,y=0; bool done=false;
        for(int t=0;t<limit;t++){
            LL p=y*W+x;
            int k=g[p];
            if(k==nref-2){
                LL u=delta[h],v=delta[(h+3)&3];
                auto get=[&](int a,int b){
                    auto i=g.find(p+a*u+b*v);return i==g.end()?0:i->second;
                };
                if(get(-3,-4)==5*nref-1){
                    int a=4*nref-6-get(-4,-3),b=4*nref-5-get(-2,-5),c=nref-2-get(3,-3);
                    if(unsigned(a)<nref-4&&unsigned(b)<nref-3&&unsigned(c)<nref-1){
                        int j=(a*(nref-3)+b)*(nref-1)+c;
                        bool ok=true;
                        for(int r=0;r<13&&ok;r++)for(int i=low[r];i<=4&&ok;i++)
                            ok=(get(i,i+r-6)==expected[j][r][i+5]);
                        if(ok)for(auto z:g){
                            LL dx=(z.first-p+W/2+W*(2*limit))%W-W/2;
                            LL dy=(z.first-p-dx)/W;
                            LL xx=h==0?dy:h==1?dx:h==2?-dy:-dx;
                            LL yy=h==0?-dx:h==1?dy:h==2?dx:-dy;
                            LL off=yy-xx;
                            if(xx>=5&&off>=-6&&off<=6){ok=false;break;}
                        }
                        if(ok){
                            done=true;cout<<"entry "<<t<<" "<<j<<" "<<x<<" "<<y<<" "<<h<<endl;
                            break;
                        }
                    }
                }
            }
            if(k>=int(w.size())){
                done=true;cout<<"exhausted "<<t<<" -1 "<<x<<" "<<y<<" "<<h<<endl;
                break;
            }
            ++g[p];
            h=(h+(w[k]=='L'?3:1))&3;
            x+=(h==1)-(h==3);y+=(h==0)-(h==2);
        }
        if(!done)cout<<"horizon "<<limit<<" -1 "<<x<<" "<<y<<" "<<h<<endl;
    }
    cerr<<"tested "<<tested<<endl;
}
