"""Reproduce and audit the finite screen. Use a fresh directory for each pass."""
import argparse,csv,sys,subprocess,hashlib
from pathlib import Path
from collections import Counter,defaultdict
from itertools import chain
import scan
def write(p,rows):
    with p.open("w") as f:
        wr=csv.DictWriter(f,list(rows[0]),lineterminator="\n")
        wr.writeheader()
        wr.writerows(rows)
def run(dense,sparse,targets,out,spec):
    prefix=Path(__file__).resolve().parent
    sys.path.insert(0,str(prefix.parent/"realisation"))
    import six,target
    with targets.open("w") as f:
        for d in six.splits:
            g=target.history(6,d)
            assert d==tuple(k-g[p] for k,p in [(18,(-4,-3)),(19,(-2,-5)),(4,(3,-3))])
            assert all(-5<=x<=4 and target.zone(x,y) for x,y in g)
            for i in range(-6,7):
                print(*(g[x,x+i] for x in range(-5,6)),file=f)
    def compute(app,words,H):
        lines="".join(w+"\n" for w in words)
        proc=subprocess.run([app,targets,str(H)],input=lines,text=True,check=True,capture_output=True)
        return proc.stdout.splitlines()
    controls=[r["rule"] for r in target.load() if r["n"]=="6"]
    known=compute(dense,controls,1000000)
    assert known==compute(sparse,controls,1000000) and len(known)==10
    totals=[];records=[]
    for group,first,last,limit in spec:
        directory=out/group
        seen=Counter();edges=defaultdict(list);success=defaultdict(list)
        inputs=defaultdict(hashlib.sha256)
        for i,batch in scan.batches(scan.spells(first,last)):
            header=(directory/f"{i}.sum").read_text().split()
            assert header[:3]==[str(i),hashlib.sha256(("".join(w+"\n" for w in batch)).encode()).hexdigest(),str(len(batch))]
            path=directory/f"{i}.txt"
            events=path.read_text().splitlines() if path.exists() else []
            assert Counter(line.split()[0] for line in events)==Counter(hit=int(header[3]),edge=int(header[4]))
            assert len({e.split()[1]for e in events})==len(events)
            assert {e.split()[1]for e in events}<=set(batch)
            for w in batch:
                seen[len(w)]+=1
                inputs[len(w)].update((w+"\n").encode())
            for e in events:
                typ,w,*_=e.split()
                if typ=="hit":success[len(w)].append(e)
                else:edges[len(w)].append(w)
        assert len(list(directory.glob("*.sum")))==i+1
        for n in range(first,last+1):
            direct=success[n]
            again=compute(sparse,[e.split()[1]for e in direct],limit)
            assert again==direct
            extra=compute(sparse,edges[n],limit)
            assert all(e.startswith("hit ") for e in extra)
            allhits=sorted(direct+extra)
            totals.append(dict(length=n,clocks=limit,tested=seen[n],dense_hits=len(direct),
                sparse_reruns=len(edges[n]),extra_hits=len(extra),confirmed=len(allhits),
                words_sha256=inputs[n].hexdigest(),
                reruns_sha256=hashlib.sha256("".join(w+"\n" for w in edges[n]).encode()).hexdigest()))
            for e in allhits:
                _,w,t,j,x,y,h=e.split()
                records.append(dict(rule=w,time=t,index=j,x=x,y=y,heading=h))
    write(out/"screen.csv",totals)
    write(out/"hits.csv",records)
    print("Total",sum(r["tested"]for r in totals),"hits",len(records))
if __name__=="__main__":
    assert __debug__
    dense,sparse,targets,folder=sys.argv[1:5]
    run(dense,sparse,Path(targets),Path(folder),[("short",51,52,200000),("middle",53,54,200000),("common",55,55,400000)])
