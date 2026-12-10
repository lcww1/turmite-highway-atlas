"""Stream the volunteer dumps and reconstruct possible ordered-path matches.

Pass a directory containing highways.csv.gz and highways_hist.csv.gz. The
optional numbered map has one highway ID per line, starting with rule 1.
"""
import argparse
import csv
import gzip
import json
from collections import Counter, defaultdict
from pathlib import Path

from shape_geometry import MIRROR, vertices

ROOT = Path(__file__).resolve().parents[1]


def requirements(turns, rule):
    """Raw visit counts seen by a copy far ahead of any finite initial seed."""
    path = vertices(turns)
    dx, dy = path.pop()
    visits = Counter(path)
    lag = min((max(z)-min(z)) // abs(d)
              for z, d in zip(zip(*path), (dx,dy)) if d)
    earlier = {cell: sum(visits[cell[0]+k*dx, cell[1]+k*dy] for k in range(1, lag+1))
               for cell in visits}
    histogram = Counter()
    for cell, turn in zip(path, turns):
        count = earlier[cell]
        assert rule[count % len(rule)] == turn
        histogram[count] += 1
        earlier[cell] += 1
    prefix = "".join(rule[i % len(rule)] for i in range(len(histogram)))
    signed = [histogram[i] * (1 if v == "R" else -1) for i,v in enumerate(prefix)]
    return prefix, signed


def volunteer_word(number):
    return format(number, "b")[::-1].translate(str.maketrans("01", "LR"))


def compatible(word, prefix):
    opening = (word * (1 + len(prefix)//len(word)))[:len(prefix)]
    return opening in (prefix, prefix.translate(MIRROR))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    ap.add_argument("--rule", help="restrict output to one reviewed atlas word")
    ap.add_argument("--map", type=Path, help="optional gzipped numbered rule map")
    args = ap.parse_args()
    with (ROOT/"data/shape-review/assessments.csv").open() as f:
        entries = [r for r in csv.DictReader(f) if not args.rule or r["rule"] == args.rule]
    if not entries:
        ap.error("unknown reviewed rule")
    lookup = defaultdict(list)
    out = {}
    for row in entries:
        w = row["rule"]
        with (ROOT/"data/traces"/(w+".csv")).open() as f:
            s = "".join(w[int(r["read"])] for r in csv.DictReader(f))
        dx, dy = sorted(map(abs,vertices(s)[-1]),reverse=True)
        wind = abs(s.count("R")-s.count("L"))//4
        prefix, hist = requirements(s,w)
        lookup[len(s)].append((dx,dy,wind,w))
        out[w] = dict(required_prefix=prefix, signed_histogram=hist,
                      descriptor_ids=[], histogram_ids=[], compatible_rules=[])

    def candidates(p,x,y,h):
        for period, group in lookup.items():
            if p < period or p % period:
                continue
            k = p//period
            for dx,dy,wind,w in group:
                if (x,y,abs(h)) == (k*dx,k*dy,k*wind):
                    yield w,k

    ids = defaultdict(list)
    with gzip.open(args.directory/"highways.csv.gz","rt") as f:
        for line in f:
            idx,p,x,y,h = map(int,line.split())
            for w,k in candidates(p,x,y,h):
                ids[idx].append(w)
                out[w]["descriptor_ids"].append(idx)
    with gzip.open(args.directory/"highways_hist.csv.gz","rt") as f:
        for line in f:
            idx,p,x,y,h,counts,base = line.rstrip().split("\t")
            for w,k in candidates(*map(int,(p,x,y,h))):
                hist = json.loads(counts)
                reference = out[w]["signed_histogram"]
                if any(hist == [sign*k*v for v in reference] for sign in (1,-1)):
                    out[w]["histogram_ids"].append(int(idx))
    if args.map:
        with gzip.open(args.map,"rb") as f:
            for n,line in enumerate(f,1):
                for w in ids.get(int(line),()):
                    if compatible(volunteer_word(n),out[w]["required_prefix"]):
                        out[w]["compatible_rules"].append(n)
    print(json.dumps(out,indent=2))


if __name__ == "__main__":
    main()
