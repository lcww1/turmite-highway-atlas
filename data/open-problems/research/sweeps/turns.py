"""Check first-read conditions for a local turn. Optional blank replay tables as arguments."""
from collections import Counter
from pathlib import Path
import csv
import hashlib
import sys
from handoff import WORDS, need


def mask(i, tape):
    # Coordinates relative to (b,H). Row H-1 at b+1 already advanced on return.
    z, u = -1j, -1
    first, now = {}, {}
    for a in tape:
        need(-31 <= z.real <= 1 and -31 <= z.imag <= 1 and
             (z.real <= 0 or z.imag < 0), ("outside",z))
        need((z,u) != (1,1), "early finish")
        if z not in now:
            first[z] = a
        else:
            need(now[z] == a, ("repeat",z))
        now[z] = chr(65+(ord(a)-64)%21)
        u *= 1j if WORDS[i-1][ord(a)-65]=="L" else -1j
        z += u
    need((z,u) == (1,1), "endpoint")
    if 1-1j in first:
        need(first[1-1j]=="K", "inbound change")
        first[1-1j] = "J"
    return first


def replay(i, path, allowed):
    counts, delta = Counter(), Counter()
    prev = -57 if i==2 else None
    span, edge = 0,-187
    with path.open() as f:
        for n,row in enumerate(csv.DictReader(f),400):
            b, tape = int(row["join"]),row["tape"]
            need((int(row["word"]),int(row["n"]))==(i,n), "index")
            need((n-b)%2==0 and b+1<(0 if i==1 else 20),"join")
            if i==2:
                need(tape in allowed,"unlisted turn")
            else:
                q=(n-edge)%2
                need(b==edge-q and (len(tape)==6 if not q else len(tape) in (14,30)), "edge")
                edge=b+int(len(tape)==30)
            if prev is not None:
                delta[b-prev]+=1
            prev=b
            h=mask(i,tape)
            patch=row["cap"]
            need(len(patch)==1089,"patch")
            for z,c in h.items():
                need(patch[int(33*(z.real+31)+z.imag+31)]==c,"first read")
            counts[tape]+=1
            span+=int(row["span"])
    need(n==(36000 if i==1 else 26000), "last row")
    need(i==1 or set(counts)==set(allowed),"catalogue")
    print(i,n-399,"checked, clock",row["clock"],"predicted moves",span)
    print("join changes",sorted(delta.items()))
    if i==1:
        print("next edge",edge)
    for tape in sorted(counts,key=lambda k:(len(k),k)):
        print(len(tape),counts[tape],tape)
    with path.open("rb") as f:
        print("sha256",hashlib.sha256(f.read()).hexdigest())


if __name__=="__main__":
    turns=Path(__file__).with_name("turns2.txt").read_text().splitlines()
    need(len(set(turns))==len(turns)==18, "catalogue length")
    sites=[mask(2,t) for t in turns]
    print(len(sites),"word 2 turns, at most",max(map(len,sites)),"first reads")
    print("bounds",min(z.real for h in sites for z in h),min(z.imag for h in sites for z in h))
    if len(sys.argv)>1:
        need(len(sys.argv)==3, "supply b1.csv b2.csv")
        for i in (1,2):
            replay(i,Path(sys.argv[i]),turns)
