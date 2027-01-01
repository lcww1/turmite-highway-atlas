"""Check the streamed tables against fresh.csv and the record inequalities."""
import csv
from pathlib import Path


def need(test, detail):
    if not test:
        raise ValueError(detail)


def rows(name):
    with Path(__file__).with_name(name).open() as f:
        return list(csv.DictReader(f))


def read(name):
    data = rows(name)
    ext = data.pop()
    need(ext["k"]=="extension" and int(ext["trials"])==int(ext["returns"])>0, ext)
    levels = [{k:int(v) for k,v in r.items()} for r in data]
    n = len(levels)
    for i,r in enumerate(levels,1):
        need(r["k"]==i and r["trials"]>=r["returns"]>0, r)
        need((r["stored"]>0)==(r["rows"]>0)==(i<=n-2), r)
    for k in ("moves", "depth", "lateral"):
        levels[-1][k] = max(levels[-1][k], int(ext[k]))
    for i,(a,b) in enumerate(zip(levels,rows("fresh.csv")),1):
        for k,v in b.items():
            if (k=="stored" and i>n-2) or (i==n and k in ("trials","returns")):
                continue
            need(a[k]==int(v),(i,k,v,a[k]))
    return [max(r["depth"] for r in levels[:i]) for i in range(1,n+1)]


need(len(read("reach20.csv"))==20, "control")
heights = read("reach.csv")
need(heights == [0]*2 + [1]*5 + [2]*9 + [3]*10, heights)
factor = 4*len(heights)+2
loss = 4*sum(h+1 for h in heights)+1
need((factor,loss)==(106,317),(factor,loss))
with Path(__file__).with_name("columns.csv").open() as f:
    data = list(csv.reader(f))
for m in (4,5,6):
    row=data[m-2]
    need(int(row[0])==m and int(row[1])>=factor*m+(loss if m==6 else 0), row)
print(len(heights),"levels, coefficient",factor,"loss",loss)
