"""Regenerate the four delayed-switch candidate screens. Use verify_multiplicity.py for proofs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import csv
import subprocess
import sys


def rows(p):
    with p.open() as f:
        return list(csv.DictReader(f))


if __name__=="__main__":
    binary,output,workers = sys.argv[1:]
    root = Path(__file__).resolve().parent
    directory = Path(output)
    directory.mkdir()
    switches = rows(root/"switches.csv")
    cycles = "".join(r["turns"]+"\n" for r in rows(root.parent/"splits.csv"))

    def screen(job):
        c,i,stride,lo,hi,skip = job
        s = switches[c]
        initial = s["rule"]+" "+s["switch"]+"\n"+cycles
        with (directory/f"{lo}-{c}-{i}").open("w") as f:
            subprocess.run([binary,str(i),str(stride),str(lo),str(hi)],
                           input=initial+skip,text=True,stdout=f,check=True)

    with ThreadPoolExecutor(int(workers)) as pool:
        list(pool.map(screen,[(c,i,4,0,450000,"") for c in range(4) for i in range(4)]))
        seen = " ".join(line.split(",")[0] for p in directory.glob("0-1-*")
                        for line in p.read_text().splitlines())
        list(pool.map(screen,[(1,i,8,450000,3500000,seen) for i in range(8)]))
    for s in switches:
        hits = [line.split(",") for p in directory.glob("*-"+s["c"]+"-*")
                for line in p.read_text().splitlines() if s["replacement"] in line]
        assert len(hits)==1
        _,alt,t,c = hits[0]
        assert alt==s["replacement"] and s["destination"]==c and int(s["witness"])-int(t) in (0,332)
        print(s["c"],"to",c,"at",t)
