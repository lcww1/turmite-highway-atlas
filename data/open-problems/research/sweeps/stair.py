"""Check the finite west patch in stair.md, optionally scoring a blank replay."""
import csv
import hashlib
from collections import Counter
from pathlib import Path
import sys

from handoff import WORDS, need, state


# Coordinates relative to (X,H). Each strip ends on row 4.
FLOOR = {-8: 4, -7: 3, -6: 2, -5: 1, -4: 0, -3: -1, -2: -1, -1: -2}
PATCH = [complex(x,y) for x,b in FLOOR.items() for y in range(4,b-1,-1)]
GATES = dict(a=(-4,1), b=(-5+1j,1), c=(-3-1j,1), d=(-2-1j,1j), e=(-4,1j))
STATE = dict(A="FFIFGFGK", B="FFJFHFGK", C="FFIEKEKN", D="EEGEFFGL")
# Representative input, turn length and next state, number of accepted permutations.
TRANSITIONS = {
    "A": [("abaccdddd",14,"B",256), ("c",30,"C",1)],
    "B": [("abacddd",14,"A",60)],
    "C": [("e",6,"D",1)],
    "D": [("acc",30,"C",2), ("acabaccdddd",14,"B",1150)],
}


def tile(name):
    letters = iter(STATE[name])
    return {z: "E" if z.imag > 0 else next(letters) for z in PATCH}


def initial():
    _,_,pose,_,_,run = state(1,400)
    z,u,g = 0j,1j,{}
    for t in range(1694384):
        a = g.get(z,0)
        if t >= 1694384-len(run):
            need(a == ord(run[t-1694384])-65, "first sweep")
        g[z] = (a+1)%21
        u *= 1j if WORDS[0][a]=="L" else -1j
        z += u
    need((z,u)==pose, "first release")
    need(all(g.get(-187+394j+p,0)==ord(c)-65 for p,c in tile("B").items()), "initial B")


def move(g,z,u):
    a = ord(g[z])-65
    g[z] = chr(65+(a+1)%21)
    u *= 1j if WORDS[0][a]=="L" else -1j
    return z+u,u


def entrances(g,remaining,prefix=""):
    # Enumerate every order of the indicated counts. Outside intervening
    # the visits the field in the patch cannot change.
    for key in sorted(set(remaining)):
        if len(remaining)==1 and "d" in prefix+key and key!="d":
            continue
        field = g.copy()
        z,u = GATES[key]
        need(z-u not in g and z in g, "gate")
        for _ in range(100):
            if z not in field:
                break
            z,u = move(field,z,u)
        need(z not in field, "step guard")
        if z.real==0:
            if len(remaining)==1:
                yield prefix+key,field,z,u
        elif z.imag <= 4 and len(remaining)>1:
            yield from entrances(field,remaining.replace(key,"",1),prefix+key)


def finish(name,g,z,u,length,nxt):
    q = int(name!="C")
    need((z,u)==((q-1)*1j,1), "edge input")
    # The eastern strip has supplied the outbound passage in column X.
    # When q=1 it has also supplied its return through X.
    g[1j],g[0],g[-1j] = "EGJ"
    if q:
        g[0],g[-1j],g[-2j] = "HKK"
    z,u = -q-1j,-1
    for _ in range(length):
        need((z,u)!=(1-q,1), "early finish")
        z,u=move(g,z,u)
    need((z,u)==(1-q,1), "turn endpoint")
    if q:
        for _ in range(2):
            z,u=move(g,z,u)
        need((z,u)==(1+1j,1), "finish X")
    west = int(length==14)
    for x in range(-west,1):
        need(g[x]=="I" and g[x+1j]=="F","next intact")
    need(g[-west-1]!="I","next left obstruction")
    if nxt!="C":
        need(g[-west-1j]=="K","next K")
    need((q+1+west)%2==int(nxt!="C"),"parity")
    for p,c in tile(nxt).items():
        # The next sweep supplies a fresh E row at depth 2.
        need(("E" if p.imag==4 else g[p-west+1j])==c, "patch update")


def check():
    initial()
    print("initial B, patch size",len(PATCH))
    table={}
    for name,options in TRANSITIONS.items():
        for rep,length,nxt,count in options:
            accepted = {}
            for seq,g,z,u in entrances(tile(name),rep):
                finish(name,g,z,u,length,nxt)
                accepted[seq]=(length,nxt)
            need(rep in accepted and len(accepted)==count, "count")
            table.update({(name,s):result for s,result in accepted.items()})
            print(name,rep,length,nxt,count)
    print("accepted local sequences",len(table))
    return table


def score(path,table):
    name,edge = "B",-187
    freq = Counter()
    with path.open() as f:
        for n,row in enumerate(csv.DictReader(f),400):
            need([int(row[k]) for k in ("n","X","q")]==[n,edge,int(name!="C")],"release")
            need(STATE[name]==row["tile"],"release colours")
            s = row["incoming"]
            length,nxt = table[name,s]
            need(int(row["turn"])==length, "turn length")
            freq[name,s]+=1
            edge -= int(length==14)
            name = nxt
    need(n==36000, "last stage")
    print("blank replay",n-399,"stages, next edge and state",edge,name)
    for (key,s),v in sorted(freq.items()):
        print(key,s,v)
    print("sha256",hashlib.sha256(path.read_bytes()).hexdigest())


if __name__=="__main__":
    rules=check()
    if len(sys.argv)==2:
        score(Path(sys.argv[1]),rules)
