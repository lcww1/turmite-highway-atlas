"""Verify the two chronological first-exit tables and report finite bounds."""
import csv
import hashlib
from pathlib import Path


def need(ok, message):
    if not ok:
        raise ValueError(message)


for i, stop in [(1,36000),(2,26000)]:
    path = Path(f"w{i}.csv")
    t = (1691172,2809144)[i-1]
    longest = (0,0)
    with path.open() as f:
        it = csv.reader(f)
        need(next(it) == "word,n,record,release,exit,next,low,high,left,right".split(","), "columns")
        for j in range(400,stop+1):
            idx,n,start,b,c,end,lo,hi,mn,mx = map(int,next(it))
            need((idx,n,start) == (i,j,t), j)
            l,r = (-n,n) if i == 1 else (86-n,n+20)
            up = 8*n+((5,-7) if i == 1 else (-271,-259))[n%2]
            west = 0 if i == 1 else 8*n-(908 if n%2 == 0 else 888)+1
            need(start+up+west+7 == b < c == end-65, j)
            need(-n <= lo <= hi <= n-2 and (l-1 if i == 1 else l+1) <= mn <= mx == r-2, j)
            need(c-b >= r-1-(l if i == 1 else l+1), j)
            t = end
            longest = max(longest, (c-b,n))
        need(next(it,None) is None, "extra rows")
    print(i, "exits", stop-399, "last row", stop+1, "clock", t)
    print("last west record", start+up, "last east record", c+4)
    print("longest interval from release to exit", *longest)
    print("sha256",hashlib.sha256(path.read_bytes()).hexdigest(),path.name)
