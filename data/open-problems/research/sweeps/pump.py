"""Instrument the epoch checker to test horizontal insertion at three blocks."""
from pathlib import Path

code=Path(__file__).with_name("epoch.cpp").read_text()


def hook(at, text):
    global code
    if code.count(at)!=1:
        raise ValueError(at)
    code=code.replace(at,text+"\n"+at)


hook("int main(", r"""
// Half-open column intervals, in the initial (stationary) frame.
// The reference scale p is 6144.
const int where[]={1536,1560,1562,3120,3122};
vector<int> cuts[5];
int countpass[3];
void checkmove(int x,int dir){
    if(dir%2==0)return;
    int cut=x+(dir==1);
    if(cut<where[0] || cut>where[4])return;
    for(int j=0;j<5;++j)
        if(cut==where[j])cuts[j].push_back(4*d+dir);
}
""")
hook("    W=p+21;",'    need(p==6144,"insertion scale");')
hook("            u+=dx[dir];d+=dz[dir];++work;",'            checkmove(u-i,dir);')
hook("        cap(type);",r"""
        need(W-i-4>where[4],"cap overlap");
        for(int j=0;j<3;j++){
            int k=j+(j==2);
            need(!cuts[k].empty() && cuts[k]==cuts[k+1],"crossing lists");
            countpass[j]+=cuts[k].size();
        }
        for(auto& v:cuts)v.clear();
        if(i==0 || i==1023 || i==1399 || i==1499)
            cout<<"rows "<<i+1<<" crossings "<<countpass[0]<<" "<<countpass[1]<<" "<<countpass[2]<<endl;
""")
hook("        if(i==p)mid=work;",'        if(i==1500)return 0;')
print(code)
