"""Compare all overlapping clocks and contacts, then compute the last opposite-record bound."""
import csv
from pathlib import Path
from handoff import need

with open("w1.csv") as f:
    clocks = {int(r["n"]): int(r["next"]) for r in csv.DictReader(f)}
with open("stair.csv") as f:
    contacts = {int(r["n"]): (int(r["X"]), int(r["turn"])) for r in csv.DictReader(f)}

t = 6092622
matched = 0
for row in csv.DictReader(Path(__file__).with_name("epochs.csv").read_text().splitlines()):
    p = int(row["p"])
    start = t
    n = 2*p-2
    with open(f"trace-{p}.csv") as f:
        for line in csv.reader(f):
            index,x,turn,delta = map(int,line)
            n += 1
            need(n==index, "trace order")
            previous,t = t,start+delta
            if n<=36000:
                need((x,turn)==contacts[n] and t==clocks[n], ("overlap",n))
                matched += 1
    need(n==4*p-2 and t-start==int(row["elapsed"]), "endpoint")
need(n==98302 and t==98127975434 and matched==35234, "coverage")
print("matching transitions", matched)
print("last west record", previous+8*n+5)
