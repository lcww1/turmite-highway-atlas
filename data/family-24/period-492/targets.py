"""Generate exact entry histories in lexicographic (a,b,c) order."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"realisation"))
import target

def splits(n):
    return list(product(range(n-4),range(n-3),range(n-1)))

def table(n):
    lines=[]
    for d in splits(n):
        g=target.history(n,d)
        assert d==tuple(k-g[p] for k,p in [(4*n-6,(-4,-3)),(4*n-5,(-2,-5)),(n-2,(3,-3))])
        assert g[0,0]==n-2 and g[-3,-4]==5*n-1 and all(-5<=x<=4 and target.zone(x,y) for x,y in g)
        for k in range(-6,7):lines.append(" ".join(str(g[x,x+k]) for x in range(-5,6)))
    return "\n".join(lines)+"\n"

if __name__=="__main__":
    for k in range(5,8):
        Path(f"targets{k}.txt").write_text(table(k))
