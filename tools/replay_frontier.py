"""Rebuild both numerical witnesses from blank. Select --late-twelve, --radeon-twelve or --radeon-ten after the executables for twelve-letter records."""

import concurrent.futures
import csv
import hashlib
import mmap
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
cpp, exe = (Path(x).resolve() for x in sys.argv[1:3])
data_dir = Path(__file__).resolve().parents[1] / "data"
args = sys.argv[3:]
late = args[:1] == ["--late-twelve"]
radeon = args[:1] == ["--radeon-twelve"]
deep = args[:1] == ["--radeon-ten"]
if late or radeon or deep:
    args = args[1:]
root = data_dir / ("radeon-ten" if deep else "radeon-twelve" if radeon else "late-twelve" if late else "frontier")
folder = root.parent / "traces"


def table(name):
    with (root / name).open() as f:
        return {r["rule"]: r for r in csv.DictReader(f)}


records = table("records.csv")
entries = table("entries.csv")
proofs = {r["rule"]: r for r in json.loads((root / "independent.json").read_text())}


def check(r):
    w = r["rule"]
    record = records[w]
    replay = subprocess.run(
        [str(cpp), w, r["period"], r["dx"], r["dy"], record["full_onset"]], check=True, capture_output=True
    )
    assert replay.stderr.decode().strip() == r["message"], w
    assert replay.stdout == (folder / (w + ".csv")).read_bytes(), w
    a, b, c = map(int, r["message"].split()[1:])
    p, dx, dy = [int(r[s]) for s in ("period", "dx", "dy")]
    lo = max(0, a - 1)
    with tempfile.TemporaryDirectory() as tmp:
        fp = Path(tmp) / "window.csv"
        bp = Path(tmp) / "grid"
        meta = subprocess.check_output(
            [str(exe.resolve()), w, str(lo), str(c + p + 1), str(c), str(fp), str(bp)], text=True
        )
        bounds = list(map(int, meta.strip().split()[-4:]))
        x1, y1, x2, y2 = bounds
        W = x2 - x1 + 1
        with bp.open("rb") as tape:
            raw = mmap.mmap(tape.fileno(), 0, access=mmap.ACCESS_READ)
        assert len(raw) == W * (y2 - y1 + 1)
        events = [tuple(map(int, v[1:])) for v in list(csv.reader(fp.open()))[1:]]
        assert len(events) == c + p + 1 - lo and any([dx, dy])
        clocks = [0, 0, 0]
        for i in range(c - lo + 1):
            x, y, h, col = events[i]
            for j in range(3):
                if (x + dx, y + dy, h, col)[: j + 2] != events[i + p][: j + 2]:
                    clocks[j] = lo + i + 1
        assert clocks == [a, b, c]
        tail = events[c - lo : c - lo + p]
        data = (folder / (w + ".csv")).read_bytes()
        assert hashlib.sha256(data).hexdigest() == r["trace_sha256"]
        assert list(csv.reader(data.decode().splitlines()))[1:] == [
            [str(i), *map(str, e)] for i, e in enumerate(tail)
        ]
        # The incoming directions give the ordered edge cycle up to one place.
        hs = [e[2] for e in tail]
        assert not any(p % q == 0 and hs == hs[:q] * (p // q) for q in range(1, p))

        def before(x, y):
            return raw[(y - y1) * W + x - x1] if x1 <= x <= x2 and y1 <= y <= y2 else 0

        writes = {}
        for x, y, h, col in tail:
            assert writes.get((x, y), before(x, y)) == col
            writes[x, y] = (col + 1) % len(w)
        # Walk every distinct ray only up to the finite support of before and after.
        # Beyond the rectangle in the direction of travel both sides are zero.
        minx = min(x1, min(x for x, y in writes))
        maxx = max(x2, max(x for x, y in writes))
        miny = min(y1, min(y for x, y in writes))
        maxy = max(y2, max(y for x, y in writes))
        seen = set()
        for x, y in writes:
            while minx <= x <= maxx and miny <= y <= maxy and (x, y) not in seen:
                seen.add((x, y))
                assert before(x, y) == writes.get((x + dx, y + dy), before(x + dx, y + dy))
                x += dx
                y += dy
        result = dict(
            rule=w,
            onsets=clocks,
            least_period=p,
            dx=dx,
            dy=dy,
            entry=tail[0],
            bounds=bounds,
            forward_comparisons=len(seen),
            tape_sha256=hashlib.sha256(raw).hexdigest(),
            window_sha256=hashlib.sha256(fp.read_bytes()).hexdigest(),
            trace_sha256=r["trace_sha256"],
        )
        assert json.loads(json.dumps(result)) == proofs[w], w
        verify_entry(w, record, p, c, dx, dy, bounds, raw, tail)
        raw.close()
        print(w, clocks, p, dx, dy, "PASS", flush=True)


def verify_entry(w, record, p, t, dx, dy, bounds, raw, tail):
    rows = (data_dir / "frontier/lean/Cases" / (w + ".lean")).read_text().splitlines()
    assert "def clock : Nat := " + str(t) in rows and "def period : Nat := " + str(p) in rows
    zone = next(x for x in rows if x.startswith("def band "))
    face = next(x for x in rows if x.startswith("def a0 "))
    a, b, W, H, M, rotors, ux, uy = re.fullmatch(
        r"def band : Zone := ⟨⟨(-?\d+),(-?\d+),(\d+),(\d+)⟩,0x([a-f0-9]+),⟨\[([.a-z,]+)\],by decide⟩,\((-?\d+),(-?\d+)\)⟩",
        zone,
    ).groups()
    a, b, W, H, M = int(a), int(b), int(W), int(H), int(M, 16)
    assert (int(ux), int(uy)) == (dx, dy) and "".join(
        {".left": "L", ".right": "R"}[k] for k in rotors.split(",")
    ) == w
    x, y, h, code = re.fullmatch(
        r"def a0 : Packed := ⟨\((-?\d+),(-?\d+)\),\.([a-z]+),0x([a-f0-9]+)⟩", face
    ).groups()
    code = int(code, 16).to_bytes(W * H, "little")
    mask = M.to_bytes((W * H + 7) // 8, "little")
    left, south, right, north = bounds
    board = raw
    assert tuple(tail[0][:3]) == (int(x), int(y), ["north", "east", "south", "west"].index(h))

    def actual(u, v):
        return (
            board[(v - south) * (right - left + 1) + u - left]
            if left <= u <= right and south <= v <= north
            else 0
        )

    def packed(u, v):
        if not (a <= u < a + W and b <= v < b + H):
            return 0
        # Zone.raw uses a byte per cell. Higher bytes can affect residues modulo 12.
        return code[(v - b) * W + u - a] % len(w)

    seen = set()
    for j in range(W * H):
        if not (mask[j // 8] & (1 << (j % 8))):
            continue
        u, v = a + j % W, b + j // W
        while (
            min(a, left) <= u <= max(a + W - 1, right)
            and min(b, south) <= v <= max(b + H - 1, north)
            and (u, v) not in seen
        ):
            seen.add((u, v))
            assert actual(u, v) == packed(u, v), (w, u, v)
            u += dx
            v += dy
    # Every further translate has left the enclosing rectangle for good.
    assert entries[w] == dict(
        rule=w,
        move=str(t),
        mask_cells=str(M.bit_count()),
        ray_cells_tested=str(len(seen)),
        entry_sha256=hashlib.sha256(board).hexdigest(),
        entry_test="pass",
    )


jobs = table("replays.csv")
assert len(jobs) == (21 if deep else 20 if radeon else 7 if late else 1244) and jobs.keys() == records.keys() == proofs.keys() == entries.keys()
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    list(pool.map(check, [jobs[w] for w in args] if args else jobs.values()))
