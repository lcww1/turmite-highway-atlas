// Western dynamics of word 1, with unknown past below the initial 12 rows.
// Usage: ./epoch 384 < dyad.in     (p = 384 times a power of two)
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
const string rule="LLRLRRLLLRLLLLLLLLLRL";
int p,i,W,u,d,cols,rows;
long long work;
int maxdepth=0, deepest=0;
vector<string> grid;
struct Template { string start,fill,patch,end; } model[17];

void need(bool b,const char* label){
    if(!b){
        cerr<<label<<" p="<<p<<" i="<<i<<" width="<<W<<" u="<<u<<" depth="<<d<<endl;
        exit(2);
    }
}
string profile(int a,int depth){
    const auto &m=model[depth];
    string s=m.start+string(a+21-48,m.fill[0]);
    for(int j=48;j<a;j*=2)s.replace(j+5,14,m.patch);
    s.replace(a+4,17,m.end);
    return s;
}
// Coordinates relative to the moving west end and record row.
// Only the top 'rows' levels are stored. An older read fails the proof.
inline char& at(int x,int z){
    return grid[(i+rows+2-z)%rows][x-i+2*p+2];
}
void compare(int a){
    for(int z=2;z<=13;z++){
        string s=profile(a,z);
        for(int x=0;x<W;x++){
            if(at(x,z)!=s[x]){
                cerr<<"expected "<<s[x]<<" got "<<at(x,z)<<endl;
                u=x;d=z;need(false,"output");
            }
        }
    }
}
void match(int x,int z,const string& needstr){
    for(char c:needstr){
        if(c!='*' && at(x,z)!=c){
            cerr<<"mask at "<<x<<","<<z<<" wants "<<c<<" got "<<at(x,z)<<endl;
            need(false,"contact");
        }
        --z;
    }
}
void cap(char type){
    bool small=type=='S',large=type=='L';
    int b=W-!small;
    need((W&1)==!small && d==(small?7:6),"pose");
    if(!small){
        match(b,8,large?"*HG*":"*HGE");
        need(at(b,8)=='K'||at(b,8)=='L',"lower cell");
    }
    if(large){
        match(b-3,6,"FE");match(b-2,7,"JGE");match(b-1,7,"HG");
    }else{
        match(b-1,6,"FE");
        if(!small)match(b,4,"EEE");
    }
    // X itself belongs to the eastern invariant. Apply only the part
    // of the turn west of X. See edge.py for the exposure at X.
    string tape=small?"JGFEEH":(large?"HKKKILLLJGGHKHHILIIJJGFEEHJKMJ":"HKKKILLLJGFEEH");
    if(!small && at(b,8)=='L')tape.replace(0,8,"HLKKIMLL");
    int dir=3;u=b;d=7;
    const int dx[]={0,1,0,-1}, dz[]={-1,0,1,0};
    for(char c:tape){
        need(u>=b-3 && u<=W && d>=5 && d<=8,"turn");
        if(u<W){
            need(at(u,d)==c,"read");
            ++at(u,d);
        }
        dir=(dir+(rule[c-'A']=='L'?3:1))%4;
        u+=dx[dir]; d+=dz[dir];
    }
    need(u==b+1 && d==6 && dir==1,"turn end");
}
int main(int argc,char**argv){
    need(argc==2 || (argc==3 && string(argv[2])=="trace"),"supply p [trace]");
    p=atoi(argv[1]);
    need(p>=384 && p<=49152 && p%384==0 && ((p/384)&(p/384-1))==0,"scale");
    for(int z=2;z<=13;z++){
        auto &m=model[z];cin>>m.start>>m.fill>>m.patch>>m.end;
        need(m.start.size()==48 && m.fill.size()==1 && m.patch.size()==14 && m.end.size()==17,"template");
    }
    W=p+21;cols=3*p+32;rows=p+128;
    grid.assign(rows,string(cols,'A'));
    for(int z=2;z<=13;z++){
        string s=profile(p,z);
        for(int x=0;x<W;x++)at(x,z)=s[x];
    }
    const int dx[]={0,1,0,-1}, dz[]={-1,0,1,0};
    int turn[21];
    for(int j=0;j<21;j++)turn[j]=rule[j]=='L'?3:1;
    long long mid=0,clock=0;
    for(i=0;i<2*p;){
        char type=i<p?'M':(i%2?'S':'L');
        u=0;d=2;
        int dir=2;
        auto start=work;
        while(u<W){
            need(u>=-1 && d>=2 && d<=i+13 && d<rows+2,"bounds");
            maxdepth=max(maxdepth,d);deepest=max(deepest,d-i);
            char& c=at(u,d);
            dir=(dir+turn[c-'A'])&3;
            c=c=='U'?'A':c+1;
            u+=dx[dir];d+=dz[dir];++work;
            need(work-start<100000000,"duration");
        }
        need(dir==1,"east");
        cap(type);
        int n=2*p-1+i, X=W-n, b=X-(W&1);
        int len=type=='M'?14:(type=='L'?30:6);
        clock+=8*n+12-12*(n%2)+work-start+2*(n-29-X)+10+4*(n-30-b)+len+220-24*(n%2)+65;
        if(argc==3)cerr<<n<<","<<X<<","<<len<<","<<clock<<"\n";
        if(type!='M')++W;
        ++i;
        if(i==p)mid=work;
        at(-1,2)='A';at(0,2)='C';at(1,2)='F';
        fill_n(&at(2,2),W-2,'E');
    }
    need(W==2*p+21,"width");
    compare(2*p);
    cout<<p<<","<<2*p-1<<","<<4*p-1<<","<<mid<<","<<work-mid<<","<<maxdepth<<","<<deepest<<","<<clock<<endl;
}
