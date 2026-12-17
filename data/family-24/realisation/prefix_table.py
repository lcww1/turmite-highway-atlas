"""Recompute the retained prefixes for all templates from blank."""
import csv
from pathlib import Path
import subprocess
import sys
from target import history, prefix, key, cycle, flip, threshold

folder = Path(__file__).resolve().parent


def records():
    def read(file):
        with file.open() as f:
            return list(csv.DictReader(f))
    for n,d,t in [(5,(0,1,0),8817704198),(65,(60,58,3),535619822),
                  (143,(0,138,140),12885009212),(283,(275,0,281),52119439389)]:
        yield n,d,"L"*(n-2)+"RL",t+10*(80*n-68),"reference"
    for s in read(folder.parent/"selection"/"rules.csv"):
        yield 5,(0,1,int(s["c"])),s["rule"],int(s["certified_from"]),"selection"
    for source,table in [("six",folder/"six.csv"),("multiplicity",folder.parent/"multiplicity"/"rules.csv")]:
        for s in read(table):
            yield int(s.get("n",6)),tuple(int(s[j]) for j in "abc"),s["rule"],int(s["certified_from"]),source


def one(n,d,w,T,source,response):
    header,*cells=response.strip().splitlines()
    stamp,x,y,h,rights,peak,when,u,v=map(int,header.split())
    g={(a,b):j for a,b,j in [map(int,z.split()) for z in cells]}
    assert T==stamp and 0<=when<T and 0<=h<4 and len(g)==len(cells)
    assert g==history(n,d)
    B=max(6*n-3,peak)
    assert cycle(w,6*n-3)==prefix(n)
    return dict(n=n,a=d[0],b=d[1],c=d[2],rule=w,source=source,time=T,x=x,y=y,heading=h,
                rights=rights,peak=peak,last_new_read=when,peak_x=u,peak_y=v,B=B,threshold=threshold(cycle(w,B)))


def make(program):
    cases=list(records())
    query="".join(f"{w} {t}\n" for n,d,w,t,source in cases)
    reply=subprocess.check_output([program],input=query,text=True)
    parts=reply.split("end\n")
    assert parts[-1]==""
    return [one(*case,z) for case,z in zip(cases,parts[:-1],strict=True)]


if __name__=="__main__":
    assert __debug__
    result=make(sys.argv[1])
    with (folder/"prefixes.csv").open() as f:
        assert [{k:str(v) for k,v in r.items()} for r in result]==list(csv.DictReader(f))
    print("All unwrapped histories and visit maxima match.")
