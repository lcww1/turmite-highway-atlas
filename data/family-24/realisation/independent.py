"""Optional Golly 5.0 and pinned production CPU endpoint check. Use fresh output."""
import sys,json
from pathlib import Path
from collections import Counter

sys.path.insert(0,str(Path(sys.argv[1]).resolve()/"src"))
import bridge as b
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True)
rows=[]
for n,T,head in [(5,1034,(-1,-3,2)),(6,2112,(-4,0,2)),(7,1645,(-1,-2,1)),(8,1913,(-1,-2,1))]:
    w="L"*(n-2)+"RL"
    rule=b.ROOT/"rules"/(b.PREFIX+w+".rule")
    if not rule.exists():b.generate(w,rule.parent)
    d=out/w
    d.mkdir()
    seed=b.blank(w)
    info,records=b.run_cpu(seed,[T,T+1],d,monitor=False)
    assert info["status"]=="PASS"
    x=y=h=0
    g=Counter()
    for t in range(T+2):
        if t==T:
            assert (x,y,h)==head and g[x,y]==6*n-3
        if t>=T:
            proc,state=b.run_golly(seed,t,d,f'g{t}',monitor=False,golly_version="5.0")
            expected=dict(seed,step=t,head=[x,y,h,1],cells=[[a,c,v%n] for (a,c),v in g.items() if v%n])
            assert proc["status"]=="PASS"
            assert b.canonical(b.normalise(expected))==b.canonical(records[t-T]["state"])==b.canonical(state)
            rows.append(dict(rule=w,step=t,head=state["head"],sha256=b.digest(state)))
        else:
            assert g[x,y]<6*n-3
        h=(h+(1 if w[g[x,y]%n]=="R" else -1))%4
        g[x,y]+=1
        x+=[0,1,0,-1][h]
        y+=[1,0,-1,0][h]
(out/"endpoints.json").write_text(json.dumps(rows,indent=2)+"\n")
print(len(rows),"identical CPU, Golly and literal endpoint states")
