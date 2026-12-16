"""Check the 29-right selection study. Use --blank for literal replays."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from verify_shapes import read_rows
from verify_extensions import ROOT, record, window, replay, compile_walkers, table
from verify_exceptions import blocks, exceptional
from shape_geometry import DELTAS, primitive, shape_word, vertices
from scan_shape_sources import compatible, requirements

DATA = ROOT/"data"
FAMILY = DATA/"family-24"
HERE = FAMILY/"selection"
OPENING = ("LLLRL"*6)[:27]
TARGETS = [r["turns"] for r in read_rows(FAMILY/"splits.csv")]


def ints(row, strings=()):
    return {k:v if k in strings else int(v) for k,v in row.items()}


def multiplicity(n,d):
    """Count translated copies of each departure at a site far up the strip."""
    a,b,c = d
    t = exceptional(n,d)+exceptional(n,(n-5-a,n-4-b,n-2-c))
    # vertices starts north. Rotate its displacements into the east-facing frame.
    path = [(y,-x) for x,y in vertices(t)]
    assert path[-1]==(2,2)
    return Counter((y-x,x%2) for x,y in path[:-1])


def busiest():
    # Lap counts are affine. The first evaluation and four independent
    # differences determine their coefficients. See SELECTION.md.
    slopes = [1,2,3,4,5,6,5,4,3,2,2,2,1]
    offsets = [-2,-3,-3,-5,-4,-3,-4,-5,-3,2,1,-3,-2]
    for n,d in [(5,(0,0,0)),(6,(0,0,0)),(6,(1,0,0)),(6,(0,1,0)),(6,(0,0,1))]:
        counts = multiplicity(n,d)
        assert counts=={(k-6,p):a*n+b for k,(a,b) in enumerate(zip(slopes,offsets)) for p in range(2)}
        assert max(counts.values())==6*n-3
    for t in TARGETS:
        assert requirements(t,"LLLRL")[0]==OPENING
    prior = read_rows(DATA/"period-332/volunteer-records.csv")
    assert len(prior)==144 and not any(compatible(r["word"],OPENING) for r in prior)


def survey(raw):
    reference = {int(r["n"]):ints(r) for r in read_rows(DATA/"single-right/extended/entrances.csv")}
    rows = read_rows(HERE/"survey.csv")
    assert [int(r["n"]) for r in rows]==list(range(5,690))
    prefixes = defaultdict(list)
    scores = Counter()
    for r in read_rows(HERE/"prefixes.csv"):
        n,s,count,i,a,b,c = map(int,r.values())
        assert 4<=s<=58 and count>0 and i>=0
        prefixes[n].append([s,count,i,a,b,c])
        scores[s]+=count
    assert sum(scores.values())==8012837 and scores[58]==8
    assert sum(scores[i] for i in range(15,58))==1 and scores[43]==1
    special = []
    for row in rows:
        gaps=list(map(int,row["left_gaps"].split()))
        r=ints(row,("left_gaps",))
        n=r["n"]
        w="".join("R"+"L"*v for v in gaps)
        assert len(gaps)==r["rights"] and len(w)==r["period"] and r["comparisons"]>0
        assert primitive(w)==w
        if n>=7:
            z=reference[n]
            assert all(z[k]==r[k] for k in ("step","completed_rights","x","y","heading","period","dx","dy"))
            assert w=="".join(blocks(z))
        if n==6:
            assert (r["period"],r["dx"],r["dy"])==(988,4,-4)
        elif r["rights"]==58:
            special.append(n)
            assert r["period"]==80*n-68
            if n==5:
                assert w==TARGETS[0] and r["step"]==8817704198
        else:
            assert r["rights"]==42 and r["period"]==56*n-52
        assert all(a[2]<=r["completed_rights"] for a in prefixes[n])
        if raw:
            lines=(raw/f"{n}.txt").read_text().splitlines()
            assert [list(map(int,s.split())) for s in lines]==[list(r.values())[:-1],gaps]+prefixes[n]
    assert special==[5,65,143,283]
    assert {n for n in prefixes if any(x[0]==58 for x in prefixes[n])}=={5,56,65,143,283}
    return prefixes
def zone(x,y):
    return abs(y-x)<=6 and x>=[3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5][y-x+6]
def seed(n,abc):
    m=n-2
    a,b,c=abc
    A,B,C=n-5-a,n-4-b,n-2-c
    groups=[(m,[(0,0),(0,-1),(-1,-1),(-2,0),(-3,0),(-2,-3),(1,-2),(2,-1),(1,-1),(0,1),(-1,1)]),
    (m-1,[(-1,0),(-4,1),(-5,1)]),(m-2,[(-4,0),(-3,-1),(-5,0),(-1,-3),(-1,-2),(0,-2)]),
    (m+1,[(-4,-1),(-2,-2),(-2,-1),(-3,-4),(0,-3),(1,-3)]),
    (A+1,[(-3,-2),(-4,-2)]),(A-1,[(-4,-3)]),(A+3,[(-3,-3)]),
    (B+1,[(-1,-4),(-2,-4),(-1,-5)]),(B-1,[(-2,-5)]),
    (C-1,[(2,-2),(2,-3)]),(C,[(3,-2),(3,-3)])]
    return {p:x%n for x,ps in groups for p in ps if x%n}
def measure(n,abc,g):
    exp=seed(n,abc)
    lo={p:v%n for p,v in g.items() if v%n and zone(*p)}
    return [(p,lo.get(p,0),exp.get(p,0)) for p in sorted(exp.keys()|lo.keys()) if exp.get(p,0)!=lo.get(p,0)]


def follow(n,g,d,steps):
    x=y=0
    heading=1
    board={p:v%n for p,v in g.items()}
    for i in range(steps):
        assert zone(x,y)
        u=board.get((x,y),0)
        yield x,y,heading,u
        board[x,y]=(u+1)%n
        heading=(heading+(1 if u==n-2 else 3))%4
        dx,dy=DELTAS[heading]
        x+=dx
        y+=dy
    yield board


def at_marker(n,g,d):
    u,v,w=(g.get(p,0)%n for p in [(-3,-2),(-1,-4),(3,-2)])
    assert d==(n-4-u,n-3-v,n-2-w)


def entrances(prefixes,tmp,trails):
    states=defaultdict(dict)
    for row in read_rows(HERE/"cells.csv"):
        n,r,t,x,y,h,u,v,count=map(int,row.values())
        assert zone(u,v) and count>0
        states[n,r,t,x,y,h][u,v]=count
    assert len(states)==8
    if trails:
        restored=defaultdict(dict)
        for n in (5,56,65,143,283):
            for line in (trails/f"trail{n}.txt").read_text().splitlines():
                label,*fields=line.split()
                if label=="start":
                    k=(n,*map(int,fields))
                else:
                    assert label=="cell"
                    u,v,count=map(int,fields)
                    if zone(u,v):
                        restored[k][u,v]=count
        assert states==restored
    for n in [5,56,65,143,283]:
        _,count,r,a,b,c=next(z for z in prefixes[n] if z[0]==58)
        samples=[(k,g) for k,g in states.items() if k[0]==n]
        assert len(samples)==count
        for j,((_,rr,t,x,y,h),g) in enumerate(samples):
            assert rr==r+29*j
            d=(a,b,c)
            at_marker(n,g,d)
            if n==56:
                assert (x,y,h,t,d)==(-31,-256,3,419094913,(1,51,1))
                control(g,tmp)
            elif j==count-1:
                assert not measure(n,d,g)
            else:
                assert measure(n,d,g)
                assert samples[j+1][0][2]==t+len(exceptional(n,d))
            a,b,c=n-5-a,n-4-b,n-2-c


def control(g,tmp):
    d=(1,51,1)
    actual=table(HERE/"miss56.csv")
    assert len(actual)==5308
    if tmp:
        out=tmp/"control.csv"
        subprocess.run([tmp/"forward","L"*54+"RL","419094913","419100221","-1",out,tmp/"unused"],check=True)
        assert out.read_bytes()==(HERE/"miss56.csv").read_bytes()
    run=list(follow(56,g,d,5307))[:-1]
    assert [(419094913+i,-31-x,-256-y,(h+2)%4,v) for i,(x,y,h,v) in enumerate(run)]==actual[:-1]
    expected=list(follow(56,seed(56,d),d,5307))[:-1]
    assert next(i for i,(x,y) in enumerate(zip(run,expected)) if x!=y)==9
    assert next(i for i,(x,y) in enumerate(zip(run,expected)) if (x[3]==54)!=(y[3]==54))==5306
    assert (run[-1],expected[-1])==((1,-3,1,54),(1,-3,1,52))
    assert g[1,-3]%56==1
    for value in [1,55]:
        changed={**g,(1,-3):value}
        *trace,board=follow(56,changed,d,4412)
        assert trace[-1][:2]==expected[4411][:2]
        assert [x[:3] for x in trace]==[x[:3] for x in expected[:4412]]
        shifted={(x-2,y-2):k for (x,y),k in board.items()}
        assert measure(56,d,shifted)==([((-1,-5),4,2)] if value==1 else [])


def check_screen(raw):
    summary=[ints(r,("result_sha256",)) for r in read_rows(HERE/"screen.csv")]
    assert sum(r["tested"] for r in summary)==1048573
    cases=read_rows(HERE/"candidates.csv")
    assert [r["length"] for r in summary]==[24]+list(range(26,47))
    for r in summary:
        n=r["length"]
        subset=[x for x in cases if len(x["rule"])==n]
        assert r["first64"]==len(subset)
        assert r["all332"]==sum(int(x["windows332"])>0 for x in subset)
    if raw:
        hashes=defaultdict(sha256)
        found=[]
        for file in (item for folder in raw for item in sorted(folder.iterdir(),key=lambda f:int(f.name))):
            for s in file.read_text().splitlines():
                word,pre,*_=s.split(",")
                hashes[len(word)].update((s+"\n").encode())
                if int(pre):found.append(s)
        assert found==[",".join(x.values()) for x in cases]
        assert {n:v.hexdigest() for n,v in hashes.items()}=={r["length"]:r["result_sha256"] for r in summary}
    for row in cases:
        h=int(row["windows332"])
        if h>1:
            assert h==1+(999999-int(row["first332"]))//332
    return {a["rule"]:int(a["c"]) for a in cases if int(a["windows332"])}


def check_positive(hits,tmp):
    rules=read_rows(HERE/"rules.csv")
    assert len(rules)==len(set(r["rule"] for r in rules))==22
    shared="LLLRL"*5+"LLLL"
    assert {r["c"] for r in rules if r["n"]=="46" and r["rule"].startswith(shared)}==set("0123")
    x=y=h=0
    tape=Counter()
    for _ in range(1614):
        turn=shared[tape[x,y]]
        tape[x,y]+=1
        h=(h+(1 if turn=="R" else -1))%4
        x+=DELTAS[h][0]
        y+=DELTAS[h][1]
    assert (x,y,h,tape[x,y])==(-1,-3,0,29)
    assert {r["c"] for r in rules}==set("0123")
    for row in rules:
        a=ints(row,("rule","trace_sha256"))
        w=a["rule"]
        assert w==primitive(w) and w.startswith(OPENING)
        assert len(w)==a["n"] and a["period"]==332 and a["c"]==hits.pop(w)
        folder=HERE/w
        data=folder/"trace.csv"
        assert sha256(data.read_bytes()).hexdigest()==a["trace_sha256"]
        trace,t=record(a,data)
        assert max(z[3] for z in trace)==26
        expected=TARGETS[a["c"]]
        assert t in expected+expected and shape_word(t)==shape_word(expected)
        window(a,folder,trace)
        assert (folder/"plate.png").read_bytes().startswith(b"\x89PNG\r\n\x1a\n")
        if tmp:
            replay(a,folder,tmp)
    assert len(hits)==2
    for w,c in hits.items():
        f=HERE/("short-"+w+".csv")
        rows=table(f)
        s="".join(w[x[-1]] for x in rows)
        assert next(i for i,(x,y) in enumerate(zip(s,TARGETS[c]*5)) if x!=y)=={40:495,46:410}[len(w)]
        if tmp:
            output=tmp/"short.csv"
            subprocess.run([tmp/"forward",w,str(rows[0][0]),str(rows[-1][0]+1),"-1",output,tmp/"unused"],check=True)
            assert f.read_bytes()==output.read_bytes()
    return len(rules)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true")
    parser.add_argument("--survey",type=Path)
    parser.add_argument("--screen",type=Path,nargs="+")
    parser.add_argument("--trails",type=Path)
    args=parser.parse_args()
    busiest()
    scores=survey(args.survey)
    hits=check_screen(args.screen)
    with tempfile.TemporaryDirectory() as directory:
        tmp=Path(directory) if args.blank else None
        if tmp:
            compile_walkers(tmp)
        entrances(scores,tmp,args.trails)
        total=check_positive(hits,tmp)
    print(f"685 single-right lengths, 1,048,573 candidates, {total} positive certificates and four orders checked.")
