"""Verify the atlas assessments and their cited volunteer replays, offline."""
import argparse
import csv
import gzip
import hashlib
import json
import subprocess
from collections import Counter
from math import lcm
from pathlib import Path

from shape_geometry import MIRROR, edge_pattern, shape_word, vertices
from scan_shape_sources import volunteer_word

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/"data/shape-review"


def literal_transforms(path):
    for swap in (False,True):
        for sx in (1,-1):
            for sy in (1,-1):
                yield [(sx*y,sy*x) if swap else (sx*x,sy*y) for x,y in path]


def common_strip_match(left, right):
    """Independent witness check using actual edges in a common translation cell."""
    a, b = vertices(left), vertices(right)
    dx,dy = sorted(map(abs,a[-1]),reverse=True)
    ex,ey = sorted(map(abs,b[-1]),reverse=True)
    if dx*ey != dy*ex:
        return False
    width = lcm(dx,ex)
    rise = width*dy//dx

    def reduce(x,y,h):
        q, r = divmod(x,width)
        return (r,y-q*rise,h)

    def edges(path):
        vx,vy = path[-1]
        out = set()
        for start,end in zip(path,path[1:]):
            x,y = min(start,end)
            for k in range(width//abs(vx)):
                out.add(reduce(x+k*vx,y+k*vy,start[1] == end[1]))
        return out

    # Fix the first orientation. Sweep rigid motions of the second path,
    # including ones that reverse the spatial direction of travel.
    target = edges(next(path for path in literal_transforms(a) if path[-1] == (dx,dy)))
    ax,ay,ah = min(target,key=lambda e:(dx*e[1]-dy*e[0],e))
    for path in literal_transforms(b):
        if path[-1] not in ((ex,ey),(-ex,-ey)):
            continue
        source = edges(path)
        if len(source) != len(target):
            continue
        low = min(dx*y-dy*x for x,y,h in source)
        for x,y,h in source:
            if h == ah and dx*y-dy*x == low:
                if all(reduce(px+ax-x,py+ay-y,ph) in target for px,py,ph in source):
                    return True
    return False


def read_rows(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def verify_samples(review):
    """Recheck the two long-period footprints against the archived volunteer sample."""
    manifest = json.loads((DATA/"search.json").read_text())
    targets = {}
    for r in review:
        if r["period"] in ("2788","35592"):
            w = r["rule"]
            s = "".join(w[int(e["read"])] for e in read_rows(ROOT/"data/traces"/(w+".csv")))
            targets[w] = (edge_pattern(s), strip_width(s))
    found = {w:set() for w in targets}
    for name,digest in manifest["sample_files"].items():
        f = DATA/name
        assert hashlib.sha256(f.read_bytes()).hexdigest() == digest
        with gzip.open(f,"rt") as stream:
            for record in csv.DictReader(stream):
                s = record["turns"]
                assert len(s) == int(record["published_period"])
                major,minor = sorted((abs(int(record["dx"])),abs(int(record["dy"]))),reverse=True)
                if major != minor:
                    continue
                eligible = [w for w,(key,width) in targets.items()
                            if major % key[0] == 0 and len(s) >= len(key[2])*(major//key[0])]
                if eligible:
                    width = strip_width(s)
                    for w in eligible:
                        key,wanted_width = targets[w]
                        if width == wanted_width and edge_pattern(s) == key:
                            found[w].add(record["number"])
    by_word = {r["rule"]:r for r in review}
    for w,numbers in found.items():
        expected = by_word[w]["shape_witness_number"]
        if expected:
            assert expected in numbers
        else:
            assert not numbers
        print(f"{w}: {len(numbers)} numbered footprint matches in the archived sample")


def strip_width(turns):
    path = vertices(turns)
    dx,dy = path[-1]
    assert abs(dx) == abs(dy)
    sign = 1 if dx*dy > 0 else -1
    values = [y-sign*x for x,y in path]
    return max(values)-min(values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay",type=Path,help="compiled shape_replay executable for fresh blank-start certificates")
    parser.add_argument("--check-sample",action="store_true",help="repeat the broader footprint search in the archived samples")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without Python -O")
    atlas = {r["rule"]:r for r in read_rows(ROOT/"data/highways.csv")}
    review = read_rows(DATA/"assessments.csv")
    assert {r["rule"] for r in review} == {w for w,r in atlas.items() if r["prior_status"] == "Apparently novel"}
    assert len(review) == 25
    wanted = {r["shape_witness_number"] for r in review if r["shape_witness_number"]}
    witnesses = {}
    for f in sorted(DATA.glob("*-replays.csv.gz")):
        with gzip.open(f,"rt") as stream:
            for r in csv.DictReader(stream):
                n = r["number"]
                if n in wanted:
                    if n in witnesses:
                        assert witnesses[n]["turns"] == r["turns"]
                    witnesses[n] = r
    assert witnesses.keys() == wanted
    tally = Counter()
    for r in review:
        w = r["rule"]
        prior = atlas[w]
        assert [r[k] for k in ("shape_status","traversal_status")] == [prior[k] for k in ("shape_status","traversal_status")]
        local = "".join(w[int(s["read"])] for s in read_rows(ROOT/"data/traces"/(w+".csv")))
        key = shape_word(local)
        assert hashlib.sha256(key.encode()).hexdigest() == r["ordered_turns_sha256"]
        a,b,edges = edge_pattern(local)
        assert (a,b,len(edges)) == tuple(int(r[k]) for k in ("spatial_repeat_major","spatial_repeat_minor","edges_per_spatial_repeat"))
        tally[r["shape_status"],r["traversal_status"]] += 1
        number = r["shape_witness_number"]
        if not number:
            assert r["shape_status"] == "Apparently new footprint" and not r["source"]
            continue
        ex = witnesses[number]
        turns = ex["turns"]
        assert ex["word"] == volunteer_word(int(number)) == r["witness_word"]
        assert r["witness_period"] == ex["published_period"] == str(len(turns))
        assert r["witness_highway_id"] == ex["id"] and r["witness_probe_step"] == ex["clock"]
        assert edge_pattern(local) == edge_pattern(turns) and common_strip_match(local,turns),w
        match = key == shape_word(turns)
        assert match == (r["traversal_status"] == "Earlier traversal")
        if match:
            seq = local.translate(MIRROR) if r["alignment"] == "mirror" else local
            offset = int(r["phase_offset"])
            assert (seq[offset:]+seq[:offset])*(len(turns)//len(seq)) == turns
        if args.replay:
            dx, dy = sorted((abs(int(ex["dx"])),abs(int(ex["dy"]))),reverse=True)
            output = subprocess.check_output([str(args.replay.resolve()), number, ex["published_period"],str(dx),str(dy),ex["winding"],ex["clock"]],text=True)
            assert output.split() == [ex[k] for k in ("clock","dx","dy","turns")]
    if args.check_sample:
        verify_samples(review)
    for (shape,order),n in sorted(tally.items()):
        print(f"{n:2}  {shape} / {order}")


if __name__ == "__main__":
    main()
