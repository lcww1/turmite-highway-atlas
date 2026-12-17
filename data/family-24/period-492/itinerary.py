"""Compile a proposed sequence of physical turns into a fixed blank-start rule.

One of --path FILE (a string of L/R turns in time order) or --rule WORD
--moves T (to derive such a path) is required. Coordinates start at the
origin facing north. --length tests this itinerary only.
"""
import argparse,sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"realisation"))
import target


def actual(w,t):
    if not w or set(w)-set("LR") or t<0:raise ValueError("Invalid rule or move count.")
    g=Counter()
    x=y=h=0
    for _ in range(t):
        turn=w[g[x,y]%len(w)]
        yield turn
        g[x,y]+=1
        h=(h+(1 if turn=="R" else -1))%4
        x+=target.D[h][0]
        y+=target.D[h][1]


def readout(n,turns):
    if n<5:raise ValueError("Use n at least 5.")
    g=Counter()
    x=y=h=0
    letters=list(target.prefix(n))
    for i,t in enumerate(turns):
        if t not in ("L","R"):raise ValueError(f"Unknown instruction at move {i}.")
        j=g[x,y]
        if j==len(letters):letters.append(t)
        if t!=letters[j]:
            raise ValueError(f"Move {i} demands {t} at rank {j}, already assigned {letters[j]}.")
        g[x,y]+=1
        h=(h+(1 if t=="R" else -1))%4
        x+=target.D[h][0]
        y+=target.D[h][1]
    dx,dy=target.D[h]
    lx,ly=target.D[(h-1)%4]
    d=tuple(k-g[x+a*dx+b*lx,y+a*dy+b*ly] for k,a,b in
            ((4*n-6,-4,-3),(4*n-5,-2,-5),(n-2,3,-3)))
    target.key(n,d)
    if not target.matches(g,x,y,h,target.history(n,d)):
        raise ValueError("The final protected history fails the entrance test.")
    return d,(x,y,h),"".join(letters)


def shortest(s):
    """Length minus longest proper border. A final partial copy is allowed."""
    fail=[0]*len(s)
    for i in range(1,len(s)):
        j=fail[i-1]
        while j and s[j]!=s[i]:j=fail[j-1]
        fail[i]=j+int(s[j]==s[i])
    return len(s)-fail[-1]


def compile_word(s,length=None):
    if length is None:length=shortest(s)
    if length<=0:raise ValueError("Choose a positive length.")
    if length>len(s):return target.extend(s,length)
    for j in range(length,len(s)):
        if s[j]!=s[j%length]:
            raise ValueError(f"Ranks {j%length} and {j} disagree modulo {length}.")
    w=s[:length]
    if target.repeated(w):raise ValueError("The only spelling at that length is a proper power.")
    return w


def carry(s,bits):
    if set(bits)-set("LR"):raise ValueError("Use only L and R for the free letters.")
    w=s+bits
    return w+("R" if target.repeated(w+"L") else "L")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int)
    origin=p.add_mutually_exclusive_group(required=True)
    origin.add_argument("--path",type=Path)
    origin.add_argument("--rule")
    p.add_argument("--moves",type=int)
    choice=p.add_mutually_exclusive_group()
    choice.add_argument("--length",type=int)
    choice.add_argument("--payload",help="insert these letters and reserve a final turn")
    p.add_argument("--save-path",type=Path)
    a=p.parse_args()
    if a.rule is not None and a.moves is None:p.error("Supply --moves with --rule.")
    try:
        turns="".join(actual(a.rule,a.moves)) if a.rule is not None else "".join(a.path.read_text().split())
        d,pose,s=readout(a.n,turns)
        w=compile_word(s,a.length) if a.payload is None else carry(s,a.payload)
        assert not target.repeated(w) and target.cycle(w,len(s))==s
        if "".join(actual(w,len(turns)))!=turns:raise RuntimeError("Replay failed")
    except ValueError as e:p.error(str(e))
    if a.save_path:
        with a.save_path.open("x") as f:f.write(turns+"\n")
    print(f"Split {d} after {len(turns)} moves. Required prefix {len(s)}. Shortest spelling for this itinerary {shortest(s)}. Output length {len(w)}.")
    print(w)


if __name__=="__main__":main()
