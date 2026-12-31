"""Compare the two blank replays with the earlier public edge archive."""
import csv
import gzip
import hashlib
import io
from pathlib import Path
import urllib.request

BASE = "https://raw.githubusercontent.com/lcww1/turmite-field-atlas/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/columns/transfer/"
PINS = ["684103793fbc0ddbb5de906e2365ef20969887f9", "f0552e6df19f95061e6ab5c2ad44932d2776799e"]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def analyse(i):
    name = f"{i}-new.csv.gz"
    path = Path(name)
    blob = path.read_bytes() if path.exists() else urllib.request.urlopen(BASE + name, timeout=30).read()
    digest = hashlib.sha1(b"blob " + str(len(blob)).encode() + bytes(1) + blob).hexdigest()
    require(digest == PINS[i-1], name)
    old = list(csv.reader(io.StringIO(gzip.decompress(blob).decode())))[1:]
    with open(f"run/events{i}.csv") as f:
        events = list(csv.reader(f))[1:]
    overlap = [r for r in events if 7_000_000_000 < int(r[0]) <= 8_000_000_000]
    require(overlap == [r[:8] for r in old], "prior event fields")
    times = {}
    crossings = []
    longest = (0, 0, 0)
    for index, r in enumerate(events):
        t, _, x, y, h, _, _, a = map(int, r)
        times[h] = t
        longest = max(longest, (t-a-1, a, t))
        n = y if i == 1 else -y
        if h == (0 if i == 1 else 2) and n >= 400 and index+1 < len(events):
            crossings.append((n, t, int(events[index+1][0])))
    with open(f"run/score{i}.csv") as f:
        rows = [tuple(map(int, r)) for r in list(csv.reader(f))[1:]]
    require([r[:3] for r in rows] == crossings, "incomplete score")
    for j, (n, a, b, k, left, right, *bridge) in enumerate(rows):
        require(n == j+400 and b <= 12_000_000_000, n)
        require(k == n//2-(1 if i == 1 else 30), n)
        require((left, right) == ((-n, n) if i == 1 else (86-n, n+20)), n)
        require(b-a == 8*n+((5, -7) if i == 1 else (-271, -259))[n%2], n)
        if j:
            require(bridge == [0, 0, 1, 1, 2, 1], (n, bridge))
    print("word", i, "events", len(events), "overlap", len(overlap))
    print("last N E S W", *(times.get(h, '-') for h in range(4)))
    print("onset + period >", max(min(times[h], times[h+2]) for h in (0,1) if h in times and h+2 in times))
    print("largest complete box plateau (moves, start, next record)", *longest)
    print("complete sweeps, first n, last n, start >= 8 billion", len(rows), rows[0][0], rows[-1][0],
          sum(r[1] >= 8_000_000_000 for r in rows))
    print("clean connectors", len(rows)-1, "last sweep (n,start,end,powers)", *rows[-1][:4])


for i in (1, 2):
    analyse(i)
