"""Condense the batch receipts. Edge exits are explicitly counted as censored."""
from pathlib import Path
import csv,hashlib,sys
def write(file,rows):
    with file.open("w") as f:
        out=csv.DictWriter(f, list(rows[0]),lineterminator="\n")
        out.writeheader()
        out.writerows(rows)
def read(file):
    with file.open() as f:
        return list(csv.DictReader(f))

def condense(raw,plans):
    totals=[]
    positives=[]
    for g in plans:
        folder=raw/g["name"]
        digest=hashlib.sha256()
        exits=hashlib.sha256()
        cnt=hit=edge=0
        records=[]
        inputs=sorted(folder.glob("*.sum"),key=lambda p:int(p.stem))
        assert inputs
        for i,path in enumerate(inputs):
            part,signature,n,h,e,seconds=path.read_text().split()
            assert i==int(part)==int(path.stem)
            assert int(n)==1536 or i+1==len(inputs)
            digest.update(bytes.fromhex(signature))
            cnt+=int(n)
            lines=path.with_suffix(".txt")
            items=lines.read_text().splitlines() if lines.exists() else []
            assert len(items)==int(h)+int(e)
            good=0
            for line in items:
                tag,w,*rest=line.split()
                assert int(g["min_letters"])<=len(w)<=int(g["max_letters"])
                if tag=="edge":
                    exits.update((line+"\n").encode())
                    edge+=1
                else:
                    assert tag=="hit"
                    t,j,x,y,hd=rest
                    records.append(dict(scan=g["name"],rule=w,time=t,index=j,x=x,y=y,heading=hd))
                    good+=1
            assert good==int(h)
            hit+=good
        assert len({r["rule"]for r in records})==len(records)
        positives.extend(sorted(records,key=lambda r:(len(r["rule"]),r["rule"])))
        totals.append(dict(**g,words=cnt,hits=hit,edge_exits=edge,batches=len(inputs),
                           batch_hash=digest.hexdigest(),edge_hash=exits.hexdigest()))
    write(raw/"screen.csv",totals)
    write(raw/"proposals.csv",positives)
    print(sum(int(r["hits"])for r in totals),"positive windows including repeat scans")
if __name__=="__main__":
    assert __debug__
    condense(Path(sys.argv[1]), read(Path(__file__).with_name("plans.csv")))
