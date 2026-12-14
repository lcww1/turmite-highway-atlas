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
from scan_shape_sources import requirements, volunteer_word
from shape_geometry import MIRROR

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
    output = tmp/("forward-"+sha256(a["rule"].encode()).hexdigest())
    output.mkdir(exist_ok=True)
    start, end = [table(folder/"window.csv")[i][0] for i in (0,-1)]
    result = subprocess.run([tmp/"replay", a["rule"], *[str(a[k]) for k in
                            ("period","dx","dy","certified_from")]], capture_output=True, check=True)
    assert result.stdout == (folder/"trace.csv").read_bytes()
    assert result.stderr.decode().split() == ["onsets", *[str(a[k]) for k in ("path","pose","full")]]
    step = -1 if snapshot is None else int((folder/"frame.txt").read_text().split()[1])
    info = subprocess.check_output([tmp/"forward",a["rule"],str(start),str(end+1),str(step),
                                    output/"window.csv",output/"tape.bin"])
    assert (output/"window.csv").read_bytes() == (folder/"window.csv").read_bytes()
    if snapshot is not None:
        assert info == (folder/"frame.txt").read_bytes() and (output/"tape.bin").read_bytes() == snapshot


def compile_walkers(tmp):
    for compiler, std, file, out in [("c++","c++17","replay.cpp","replay"),("cc","c11","check_window.c","forward")]:
        subprocess.run([compiler,"-O3","-std="+std,ROOT/"tools"/file,"-o",tmp/out],check=True)


def block(n, triple):
    a,b,c = triple
    m = n-2
    gaps = [0,5,1,1,4*m,4*a,4*a,1,2,8,4,4*(m-1),4*(m-1),2,4*m+1,6,0,4*(b+1),4*b,4*c+6,4*c]
    return "".join("R"+"L"*g for g in gaps)


def check_entrance(board, index, width, height, x, y, n, complement, north):
    """Use the recorded orientation. No reflection or fitted translation."""
    m = n-2
    a,b,c = complement
    patch = {(0,0):m, (0,1):m, (2,3):m, (3,4):m, (2,4):m, (1,4):m,
             (0,2):m-1, (1,2):m-1, (-1,5):m-1, (0,5):m-1,
             (2,2):m+1, (0,3):m+1, (-1,4):m-2, (0,4):m-2, (1,3):m-2,
             (3,2):(a-1)%n, (3,3):(a-1)%n, (4,2):a, (4,3):a,
             (3,0):(b-1)%n, (3,1):b, (4,0):b+1, (4,1):b+1,
             (1,0):(c-1)%n, (2,0):c, (2,1):c+1, (1,1):c+2}
    col,row = index(x,y)%width, index(x,y)//width
    # Front is the exact protected region. Beyond this loop both tapes
    # are zero because we have passed the snapshot and the finite patch.
    for u in range(-1,max(height,width,7)):
        for v in range(max(4 if u==-1 else 0,u-4),u+7):
            dx,dy = ((u,v),(v,-u),(-u,-v),(-v,u))[north]
            observed = board[index(x+dx,y+dy)] if 0<=col+dx<width and 0<=row+dy<height else 0
            assert observed==patch.get((u,v),0), (u,v,observed)


def verify_family(tmp, selected=()):
    data = json.loads((DATA/"certificates.json").read_text())
    assert [len(r["rule"]) for r in data["blank"]] == list(range(17,29))
    for a in data["blank"]:
        n = len(a["rule"])
        folder = DATA/str(n)
        assert a["rule"] == "L"*(n-2)+"RL" and a["period"] == 56*n-52
        trace, turns = record(a, folder/"trace.csv")
        window(a, folder, trace)
        assert abs(a["dx"])==abs(a["dy"])==2
        assert a["shape_id"] == data["blank"][0]["shape_id"]
        assert (folder/"onsets.txt").read_text().split() == ["onsets",*[str(a[k]) for k in ("path","pose","full")]]
        if n >= 19:
            for key in ("trace","window"):
                assert sha256((folder/(key+".csv")).read_bytes()).hexdigest()==a[key+"_sha256"]
            review = a["source_review"]
            assert review["number"]==3*2**(n-2)-1
            if n in (23,24):
                assert review["live_status"]==521
                assert [date for date,_ in review["assignments"]]==["2023-06-27","2026-09-24","2026-11-28"]
                assert volunteer_word(review["number"])==a["rule"].translate(MIRROR)
                assert turns.count("R")==42
                assert [a["dx"],a["dy"]]==([2,2] if n==23 else [-2,-2])
                assert f'{a["period"]} physical events and translated endpoint matched.' in (folder/"check.txt").read_text()
            if n in (25,26,27,28):
                assert review["checked"]=="2026-12-14"
            if n in (27,28):
                live = review["live"]
                assert live["id"]==live["period"]==0 and live["number"]==review["number"]
                assert live["iterations"]=={27:120000240,28:120000000}[n]<a["path"]
                days = ["2023-06-27","2026-09-24","2026-11-28"]
                if n==28:
                    assert review["june_2023_limit"]["lines"]==200000000<review["number"]
                    days = days[1:]
                assert [day for day,_ in review["assignments"]]==days
                assert volunteer_word(review["number"])==a["rule"].translate(MIRROR)
                assert turns.count("R")==42 and (a["dx"],a["dy"])==(-2,2)
                assert [0,0,n-7] not in a["splits"]
                assert f'{a["period"]} physical events and translated endpoint matched.' in (folder/"check.txt").read_text()
            if n in (25,26):
                live = review["live"]
                assert live["id"]==live["period"]==0 and live["number"]==review["number"]
                assert live["iterations"]==133333336<a["path"]
                assert [date for date,_ in review["assignments"]]==["2023-06-27","2026-09-24","2026-11-28"]
                assert volunteer_word(review["number"])==a["rule"].translate(MIRROR)
                assert turns.count("R")==42
                assert [a["dx"],a["dy"]]==([2,-2] if n==25 else [-2,2])
                assert a["splits"]==[[0,0,n-7],[n-2,n-4,1]]
                assert a["blocks"]==[24*n-34,32*n-18]
                assert f'{a["period"]} physical events and translated endpoint matched.' in (folder/"check.txt").read_text()
            if n==21:
                assert [k for _,k in review["assignments"]]==["22704"]*3
                assert review["descriptors"]==[[22704,1124,2,2,260]]
                numbered = review["numbered_replay"]
                phase = (numbered["clock"]-a["full"])%a["period"]
                assert phase==numbered["phase"]==73
                assert (numbered["dx"],numbered["dy"])==(-a["dx"],a["dy"])
                assert (turns[phase:]+turns[:phase]).translate(MIRROR)==numbered["turns"]
                mirror = volunteer_word(review["number"])
                assert mirror==a["rule"].translate(MIRROR)
                assert requirements(numbered["turns"],mirror)[1]==review["hist"][0][5]
                if tmp and (not selected or n in selected):
                    subprocess.run(["c++","-O3","-std=c++17",ROOT/"tools/shape_replay.cpp","-o",tmp/"number"],check=True)
                    result = subprocess.check_output([tmp/"number","1572863","1124","2","2","260","30000000"],text=True)
                    assert result.split()==[str(numbered[k]) for k in ("clock","dx","dy","turns")]
            else:
                assert [k for _,k in review["assignments"]]==["0"]*(2 if n==28 else 3)
                assert all(not review[k] for k in ("descriptors","hist","samples","seed_matches"))
        i = a["phase"]
        first, second = a["splits"]
        assert a["entry"] == a["full"]+i
        assert first != second and [x+y for x,y in zip(first,second)] == [n-2,n-4,n-6]
        blocks = [block(n, triple) for triple in a["splits"]]
        assert [len(b) for b in blocks] == a["blocks"]
        if n == 26:
            cycles = [block(22,data["balanced22"]["split"]),
                      block(24,data["blank"][24-17]["splits"][0]),blocks[0]]
            assert all(len(b)==590 for b in cycles)
            assert [max(map(len,b.split("R"))) for b in cycles]==[81,89,97]
            assert len({shape_word(b) for b in cycles})==3
        if n == 24:
            earlier = block(22, data["balanced22"]["split"])
            assert len(earlier)==len(blocks[0])==590
            assert [max(map(len, b.split("R"))) for b in (earlier,blocks[0])]==[81,89]
            assert shape_word(earlier)!=shape_word(blocks[0])
        assert all(len(b)==16*n+22+8*sum(triple) for b,triple in zip(blocks,a["splits"]))
        assert turns[i:]+turns[:i] == "".join(blocks)
        with zipfile.ZipFile(folder/"snapshot.zip") as archive:
            tape = archive.read("tape.bin")
        assert sha256(tape).hexdigest() == a["snapshot_sha256"]
        if tmp and (not selected or n in selected):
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
        if n == 21:
            assert first==[19,17,15] and second==[0,0,0] and i==358
            assert (board[index(31,107)],board[index(34,107)])==(16,17)
            assert not {(31,107),(34,107)}.intersection(r[:2] for r in trace[:i])
        if n == 18:
            assert board[index(242,921)] == 15
            assert (242,921) not in {r[:2] for r in trace[:i]}
        for j in range(t, i+a["period"]+1):
            u,v,_,c = trace[j % a["period"]]
            k = j//a["period"]
            if j == i:
                assert len(board)-board.count(0) == a["nonzero_at_entry"]
                if n >= 19:
                    heading = trace[i][2]
                    north = (heading+1)%4
                    assert north==a["frame_north"] and [u,v,heading]==a["head"]
                    assert (a["dx"],a["dy"])==((2,2),(2,-2),(-2,-2),(-2,2))[north]
                    check_entrance(board, index, width, top-bottom+1, u, v, n, second, north)
                    assert f'Entry matched at {a["entry"]}. Control rejected.' in (folder/"check.txt").read_text()
            loc = index(u+k*a["dx"], v+k*a["dy"])
            assert board[loc] == c
            board[loc] = (c+1)%n
        print(n, "from blank", a["period"], "moves, blocks", a["blocks"])
    for n, key in [(18,"balanced"),(20,"balanced20"),(22,"balanced22"),(24,"balanced24"),(26,"balanced26"),(28,"balanced28")]:
        a = data[key]
        ref = data["blank"][n-17]
        assert a["rule"] == ref["rule"]
        if n in (26,28):
            assert sha256((DATA/key/"trace.csv").read_bytes()).hexdigest()==a["trace_sha256"]
        verify_seed(n, a, DATA/key, ref["shape_id"])


def verify_seed(n, a, folder, shape):
    trace, turns = record(a, folder/"trace.csv")
    assert a["split"] == [n//2-1,n//2-2,n//2-3]
    assert turns == block(n,a["split"]) and a["period"] == 28*n-26
    assert (a["dx"],a["dy"]) == (1,1) and a["head"] == [0,0,3]
    assert draw_id(edge_pattern(turns)) == shape
    before = {(x,y):c for x,y,c in table(folder/"seed.csv")}
    assert len(before) == 27 and all(0<c<n for c in before.values())
    after = before.copy()
    x,y,h = a["head"]
    for r in trace:
        assert r == (x,y,h,after.get((x,y),0))
        after[x,y] = (r[3]+1)%n
        h = (h+(1 if r[3]==n-2 else -1))%4
        dx,dy = DELTAS[h]
        x,y = x+dx,y+dy
    assert (x,y,h) == (1,1,3)
    # Test all translated future rays. Only these finitely many sites could differ.
    support = set(before) | {(x-1,y-1) for x,y in after}
    for u,v,_,_ in trace:
        for x,y in support:
            if x-u == y-v >= 0:
                assert before.get((x,y),0) == after.get((x+1,y+1),0)
    print(n, "balanced seed verified for perpetual propagation with least period", a["period"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank", action="store_true")
    parser.add_argument("--length", type=int, choices=range(17,29), action="append",
                        help="Restrict fresh --blank replays to this length, repeatable")
    args = parser.parse_args()
    if args.length and not args.blank:
        parser.error("--length requires --blank")
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp) if args.blank else None
        if tmp:
            compile_walkers(tmp)
        verify_family(tmp, args.length)
