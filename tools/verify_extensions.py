"""Verify physical traces and onset windows. Use --blank to rerun both walks."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import zipfile

from build_shape_index import draw_id, digest
from shape_geometry import edge_pattern, shape_word, DELTAS
from verify import check_trace

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data/single-right/extended"


def table(path):
    with path.open() as stream:
        return [tuple(map(int, row.values())) for row in csv.DictReader(stream)]


def record(a, path):
    w, p, dx, dy = (a[key] for key in ("rule", "period", "dx", "dy"))
    rows = table(path)
    assert [r[0] for r in rows] == list(range(p))
    trace = [r[1:] for r in rows]
    check_trace(w, trace, dx, dy)
    turns = "".join(w[r[3]] for r in trace)
    if "shape_id" in a:
        assert draw_id(edge_pattern(turns)) == a["shape_id"]
        assert digest(shape_word(turns)) == a["traversal_id"]
    return trace, turns


def window(a, folder, trace):
    events = table(folder / "window.csv")
    start = events[0][0]
    p = a["period"]
    assert [r[0] for r in events] == list(range(start, start+len(events)))
    assert start < a["path"] <= a["pose"] <= a["full"] <= start+len(events)-3*p
    i = a["full"] - start
    assert [r[1:] for r in events[i:i+p]] == trace
    for k, name in enumerate(("path", "pose", "full"), 2):
        fails = [t for (t,x,y,h,c), (_,X,Y,H,C) in zip(events, events[p:])
                 if (x,y,h,c)[:k] != (X-a["dx"], Y-a["dy"], H, C)[:k]]
        assert fails[-1]+1 == a[name]
    last = {}
    w = a["rule"]
    for (_,x,y,h,c), (_,X,Y,H,C) in zip(events, events[1:]):
        assert 0 <= c < len(w) and c == last.get((x,y), c)
        last[x,y] = (c+1) % len(w)
        assert H == (h + (1 if w[c] == "R" else -1)) % 4 and (X-x,Y-y) == DELTAS[H]
    return start, start+len(events)


def replay(a, folder, tmp, snapshot=None):
    start, end = [table(folder/"window.csv")[i][0] for i in (0,-1)]
    result = subprocess.run([tmp/"replay", a["rule"], *[str(a[k]) for k in
                            ("period","dx","dy","certified_from")]], capture_output=True, check=True)
    assert result.stdout == (folder/"trace.csv").read_bytes()
    assert result.stderr.decode().split() == ["onsets", *[str(a[k]) for k in ("path","pose","full")]]
    step = -1 if snapshot is None else int((folder/"frame.txt").read_text().split()[1])
    info = subprocess.check_output([tmp/"forward",a["rule"],str(start),str(end+1),str(step),
                                    tmp/"window.csv",tmp/"tape.bin"])
    assert (tmp/"window.csv").read_bytes() == (folder/"window.csv").read_bytes()
    if snapshot is not None:
        assert info == (folder/"frame.txt").read_bytes() and (tmp/"tape.bin").read_bytes() == snapshot


def compile_walkers(tmp):
    for compiler, std, file, out in [("c++","c++17","replay.cpp","replay"),("cc","c11","check_window.c","forward")]:
        subprocess.run([compiler,"-O3","-std="+std,ROOT/"tools"/file,"-o",tmp/out],check=True)


def block(n, triple):
    a,b,c = triple
    m = n-2
    gaps = [0,5,1,1,4*m,4*a,4*a,1,2,8,4,4*(m-1),4*(m-1),2,4*m+1,6,0,4*(b+1),4*b,4*c+6,4*c]
    return "".join("R"+"L"*g for g in gaps)


def verify_family(tmp):
    data = json.loads((DATA/"certificates.json").read_text())
    assert [len(r["rule"]) for r in data["blank"]] == [17,18]
    for a in data["blank"]:
        n = len(a["rule"])
        folder = DATA/str(n)
        assert a["rule"] == "L"*(n-2)+"RL" and a["period"] == 56*n-52
        trace, turns = record(a, folder/"trace.csv")
        window(a, folder, trace)
        i = a["phase"]
        first, second = a["splits"]
        assert a["entry"] == a["full"]+i
        assert first != second and [x+y for x,y in zip(first,second)] == [n-2,n-4,n-6]
        blocks = [block(n, triple) for triple in a["splits"]]
        assert [len(b) for b in blocks] == a["blocks"]
        assert turns[i:]+turns[:i] == "".join(blocks)
        with zipfile.ZipFile(folder/"snapshot.zip") as archive:
            tape = archive.read("tape.bin")
        assert sha256(tape).hexdigest() == a["snapshot_sha256"]
        if tmp:
            replay(a, folder, tmp, tape)
        frame = (folder/"frame.txt").read_text().split()
        x,y,h = map(int,frame[3:6])
        left,bottom,right,top = map(int,frame[7:])
        width = right-left+1
        assert len(tape) == width*(top-bottom+1) and max(tape)<n
        t = int(frame[1])-a["full"]
        assert 0 <= t <= i and (x,y,h) == trace[t][:3]
        board = bytearray(tape)
        def index(u,v):
            assert left <= u <= right and bottom <= v <= top
            return (v-bottom)*width+u-left
        if n == 18:
            assert board[index(242,921)] == 15
            assert (242,921) not in {r[:2] for r in trace[:i]}
        for j in range(t, i+a["period"]+1):
            u,v,_,c = trace[j % a["period"]]
            k = j//a["period"]
            if j == i:
                assert len(board)-board.count(0) == a["nonzero_at_entry"]
            loc = index(u+k*a["dx"], v+k*a["dy"])
            assert board[loc] == c
            board[loc] = (c+1)%n
        print(n, "from blank", a["period"], "moves, blocks", a["blocks"])
    a = data["balanced"]
    assert a["rule"] == data["blank"][1]["rule"]
    folder = DATA/"balanced"
    trace, turns = record(a, folder/"trace.csv")
    assert turns == block(18,[8,7,6]) and a["period"] == 478
    assert draw_id(edge_pattern(turns)) == data["blank"][1]["shape_id"]
    before = {(x,y):c for x,y,c in table(folder/"seed.csv")}
    assert len(before) == 27 and all(0<c<18 for c in before.values())
    after = before.copy()
    x,y,h = a["head"]
    for r in trace:
        assert r == (x,y,h,after.get((x,y),0))
        after[x,y] = (r[3]+1)%18
        h = (h+(1 if r[3]==16 else -1))%4
        dx,dy = DELTAS[h]
        x,y = x+dx,y+dy
    assert (x,y,h) == (1,1,3)
    # Test all translated future rays. Only these finitely many sites could differ.
    support = set(before) | {(x-1,y-1) for x,y in after}
    for u,v,_,_ in trace:
        for x,y in support:
            if x-u == y-v >= 0:
                assert before.get((x,y),0) == after.get((x+1,y+1),0)
    print("Balanced seed verified for perpetual propagation with least period 478.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp) if args.blank else None
        if tmp:
            compile_walkers(tmp)
        verify_family(tmp)
