"""Instrument the word 1 replay in joins.cpp. Emit C++ on stdout."""
from pathlib import Path
s=Path(__file__).with_name("joins.cpp").read_text()


def patch(old,new):
    global s
    if s.count(old)!=1:
        raise ValueError(old)
    s=s.replace(old,new)


patch('    puts("word,n,join,cap,span,clock,tape");','    puts("n,X,q,incoming,tile,turn");')
patch('        int edge=A;','''        int edge=A;
        string incoming, tile;''')
patch('            while(x<edge){','''            int bottom[]={0,-2,-1,-1,0,1,2,3,4};
            auto inside=[&](int u,int v){
                return 1<=u && u<=8 && bottom[u]<=v && v<=4;
            };
            for(int u=8; u>0; --u){
                for(int v=4; v>=bottom[u];--v){
                    char c=cell(edge-u,H+v);
                    if(v>0) need(c=='E',"tile roof");
                    else tile+=c;
                }
            }
            bool in=false;
            while(x<edge){
                int u=edge-x,v=y-H;
                bool now=inside(u,v);
                if(now && !in){
                    if(u==4 && v==0 && d==1) incoming+='a';
                    else if(u==5 && v==1 && d==1) incoming+='b';
                    else if(u==3 && v==-1 && d==1) incoming+='c';
                    else if(u==2 && v==-1 && d==0) incoming+='d';
                    else if(u==4 && v==0 && d==0) incoming+='e';
                    else {fprintf(stderr,"u=%d v=%d\\n",u,v);need(false,"unexpected gate");}
                }
                in=now;''')
patch('printf("%d,%d,%d,%s,%lld,%lld,%s\\n",id,n,j,cap.c_str(),c-start,t,tape.c_str());','printf("%d,%d,%d,%s,%s,%zu\\n",n,edge,(n-edge)%2,incoming.c_str(),tile.c_str(),tape.size());')
print(s,end='')
