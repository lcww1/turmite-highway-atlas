// Independent verifier. Input is a list of alleged turn cycles only.
// Check one ant on an unbounded lattice with north = positive y.
// No reliance on the graph, joins, archived route labels or seed generator.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
const string S="LLRLRRLLL";  // V7 V8 and V9 repeat with this common opening.
constexpr int X[4]={0,1,0,-1},Y[4]={1,0,-1,0};
int main(){
    int id,added,heading,total=0,base=0;
    string order;
    set<string> classes;
    map<int,int> count;
    int maxWidth=0;
    while(cin>>id>>added>>heading>>order){
        int x=0,y=0,h=heading,p=order.size();
        assert(id==++total&&p>0&&(added==0||added==1)&&0<=h&&h<4);
        base+=!added;
        string headings;
        // With drift (-2,2), classes are indexed by y+x and x parity.
        map<pair<int,int>,vector<pair<int,int>>> events;
        int hi=0,lo=0,top=0;
        for(int i=0;i<p;++i){
            assert(order[i]=='L'||order[i]=='R');
            events[{x+y,x&1}].emplace_back(x,i);
            assert(x+y>=0);
            hi=max(hi,x);lo=min(lo,x);top=max(top,x+y);
            h=(h+(order[i]=='L'?3:1))%4;
            x+=X[h];y+=Y[h];headings+=char('0'+h);
        }
        assert(x==-2&&y==2&&h==heading);
        assert((headings+headings).find(headings,1)==p);
        // The least literal rotation faithfully detects cyclic equality.
        string twice=order+order;
        int least=0;
        for(int i=1;i<p;++i)if(twice.compare(i,p,twice,least,p)<0)least=i;
        assert(classes.insert(twice.substr(least,p)).second);
        int peak=0,w=hi-lo+1;
        maxWidth=max(maxWidth,top+1);
        vector<unsigned char> board(w*(top+1));
        for(auto& [key,a]:events){
            sort(a.begin(),a.end());
            int n=a.size();
            assert(n<=9);
            peak=max(peak,n);
            for(int i=0;i<n;++i)assert(order[a[i].second]==S[i]);
            // At x, remaining events have base abscissas at least x. Later
            // copies arrive in ascending order of those abscissas. Sites to
            // the left of the first are all blank and use the full prefix.
            int rank=0;
            for(int j=a.front().first;j<=a.back().first;j+=2){
                while(a[rank].first<j)++rank;
                if(S.compare(0,n-rank,S,rank,n-rank)!=0){
                    assert(rank>0&&rank<7);
                    board[key.first*w+j-lo]=rank;
                }
            }
        }
        assert(peak==9);
        // Direct stepping from the constructed finite seed for one period.
        // Only cells in this finite rectangle are touched during that test.
        x=y=0;h=heading;
        for(int i=0;i<p;++i){
            assert(lo<=x&&x<=hi&&x+y>=0&&x+y<=top);
            auto &c=board[(x+y)*w+x-lo];
            char t=S[c];assert(t==order[i]);c=(c+1)%7;
            h=(h+(t=='L'?3:1))%4;
            x+=X[h];y+=Y[h];
        }
        assert(x==-2&&y==2&&h==heading);
        ++count[p];
    }
    assert(cin.eof()&&total==79546&&base==3568);
    cout<<"Distinct cyclic orders "<<classes.size()<<"\nLeast periods "<<count.size()
        <<"\nPeriod range "<<count.begin()->first<<" to "<<count.rbegin()->first<<"\n";
    for(auto [p,n]:count)cout<<p<<","<<n<<"\n";
}
