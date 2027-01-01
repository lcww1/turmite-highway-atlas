"""Compare all incoming and outgoing rows in an epoch. Feed dyad.in then the generated profiles."""
from pathlib import Path
import sys
from switch import profile

if len(sys.argv)==2:
    p = int(sys.argv[1])
    for t,name in [(p,"M"),(p,"Q"),(2*p,"S")]:
        print(*profile(t,name),sep="\n")
else:
    code = Path(__file__).with_name("epoch.cpp").read_text()
    i = code.index("        char type=i<p?")
    print(code[:i]+"""
        if(i==p-5 || i==p+2 || i==2*p-5){
            int bottom=i==p-5?20:(i==p+2?15:21);
            for(int z=2;z<=bottom;z++){
                string s;cin>>s;
                need(int(s.size())==W,"profile width");
                for(int x=0;x<W;x++)need(at(x,z)==s[x],"switch template");
            }
        }
"""+code[i:])
