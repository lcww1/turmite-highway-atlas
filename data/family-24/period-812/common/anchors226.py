"""Check translation of both exact histories, then emit ten queries for suffix226.cpp."""
from pathlib import Path
import sys
import rays
from angles226 import seeds

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "realisation"))
import target


def require(ok):
    if not ok:
        raise ValueError("inconsistent half-period update")


def update(d):
    old = target.history(11,d)
    x = y = 0
    h = 1
    for c in rays.schedule(*d):
        require(target.zone(x,y))
        require(target.prefix(11)[old[x,y]] == c)
        old[x,y] += 1
        h = (h + (1 if c=="R" else -1)) % 4
        x += target.D[h][0]
        y += target.D[h][1]
    require((x,y,h) == (1,1,1))
    following = {(i-1,j-1):v for (i,j),v in old.items() if target.zone(i-1,j-1)}
    require(following == dict(target.history(11,target.flip(11,d))))


phases = [(2,6,6),(4,1,3)]
for d in phases:
    update(d)
sources = seeds()
check = sys.argv[1:] == ["--check"]
if check:
    saved = iter((HERE/"anchors226.txt").read_text().splitlines())
for k,x,y in [(166,24,13),(167,11,24),(168,22,7),(170,22,7),(177,11,24)]:
    require(sources[k].startswith(target.prefix(11)))
    for d in phases:
        g = target.history(11,d)
        if check:
            row = list(map(int,next(saved).split()))
            require(len(row)==11 and row[:4]==[148,x,y,226])
            require(sum(row[4:6])==131072 and row[6:8]==[0,0])
            print(k, d, row[4], row[5])
        else:
            print(sources[k][:148],x,y,226,len(g),*(z for (i,j),v in g.items() for z in (i,j,v)))
if check:
    require(next(saved,None) is None)
