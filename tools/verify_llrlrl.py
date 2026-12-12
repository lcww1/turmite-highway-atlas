"""LLRLRL. Verify the two period-220 patterns, the Figure 14 family and the Atlas trace.

Use --replay to link the finite certificate to the whole blank prefix.
Read data/period-220/README.md for the all-n column argument and proof scope.
"""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
TRACE = DATA / "traces/LLRLRL.csv"
FOLDER = DATA / "period-220"
RULE = "LLRLRL"
CLOCKS = [1076356698, 1076356699, 1076356750]
D = (-2, 2)
# Directions are indexed clockwise from north in east/north coordinates.
STEP = ((0, 1), (1, 0), (0, -1), (-1, 0))

# Proposed cyclic pre-update readings for Fig. 14. B,D,F,H occur n times.
A = "451350205200531104310544113520251225200031114200031114305540220003111420220003111420"
B, C, BACK = "013112133320", "0235", "4554"
E = "4540323133424452252120220241233034523033413200031114520245435154300540140142000311143155402200031114"
F, G, I = "2002", "200131121333200031114442522405", "45"


def shifted(q, drift):
    return q[0]+drift[0], q[1]+drift[1]


def certificate(initial, start, drift, word):
    """Check proposed turns, every local visit count, reset and the entire forward boundary."""
    assert drift != (0, 0) and drift[1] != 0 and all(0 <= c < 6 for c in initial.values())
    (x, y), h = start
    path = []
    for letter in word:
        read = int(letter)
        path.append((x, y, h, read))
        h = (h + (1 if RULE[read] == "R" else -1)) % 4
        x, y = shifted((x, y), STEP[h])
    assert ((x, y), h) == (shifted(start[0], drift), start[1])
    final = initial.copy()
    for x, y, _, read in path:
        assert (x, y) in final and final[x, y] == read, (x, y, read)
        final[x, y] = (read + 1) % 6
    border = []
    height = max(y for x,y in initial) - min(y for x,y in initial)
    for site, value in initial.items():
        q = shifted(site, drift)
        assert final.get(q, 0) == value
        if q not in initial:
            border.append(site)
            for _ in range(height // abs(drift[1])):
                q = shifted(q, drift)
                assert q not in initial
    return path, border


def figure(n):
    # Fig. 14 read across the page, then down. A dot is outside the pattern.
    rows = [".004", ".0251550", ".02220215", "000020534",
            "00002213"+"55"*n+"5", "..000025"+"33"*n+"45",
            "..000022"+"11"*n+"23", "....0000"+"00"*n+"00", "....0000"+"00"*n+"00"]
    initial = {(x, -r): int(c) for r, row in enumerate(rows)
               for x, c in enumerate(row) if c != "."}
    word = A+B*n+C+BACK*n+E+F*n+G+BACK*n+I
    assert len(word) == 220 + 24*n and (word+word[0]).count("50") == 1
    path, _ = certificate(initial, ((8, -3), 3), (-2, -2), word)
    assert len(initial) == 64 + 10*n
    return word, path


def blocks():
    """Check the offsets used in the proof. Rows increase southwards here."""
    # Word, start of its leftmost copy, incoming heading, horizontal extent, end pose.
    specs = [(A, 8,3,3, (1,8), (8,7,1)),
             (B, 8,7,1, (7,9), (10,7,1)),
             (C, 8,7,1, (8,9), (8,5,3)),
             (BACK, 10,5,3, (9,10), (8,5,3)),
             (E, 8,5,3, (0,8), (6,7,1)),
             (F, 6,7,1, (6,7), (8,7,1)),
             (G, 6,7,1, (6,9), (7,6,3)),
             (BACK, 9,6,3, (8,9), (7,6,3)),
             (I, 7,6,3, (7,7), (6,5,3))]
    for w,x,r,h,extent,end in specs:
        cols = []
        for ch in w:
            cols.append(x)
            h = (h + (1 if RULE[int(ch)] == "R" else -1)) % 4
            dx,dy = STEP[h]
            x += dx
            r -= dy
        assert (min(cols), max(cols)) == extent and (x,r,h) == end
        assert w.count("50") == int(w == A)
    for n in range(5):
        figure(n)


def factors(word, k):
    return {(word*2)[i:i+k] for i in range(len(word))}


def verify(replay=None):
    with TRACE.open() as f:
        rows = list(csv.DictReader(f))
    assert [int(r["phase"]) for r in rows] == list(range(220))
    trace = [tuple(int(r[k]) for k in ("x","y","incoming_heading","read")) for r in rows]
    word = "".join(str(r[-1]) for r in trace)
    assert word == (DATA/"coverage/evidence/llrlrl-blank-start.txt").read_text().splitlines()[-1]
    assert hashlib.sha256(word.encode()).hexdigest() == "854d3227c13816de71e62b5bac425c256b1a03492bf22fce2aedde9383f0c91d"
    assert trace[0] == (-709,599,0,2)
    initial = {}
    for x,y,h,s in trace:
        initial.setdefault((x,y),s)
    path,border = certificate(initial, ((-709,599),0), D, word)
    assert path == trace
    assert (len(initial),sum(v!=0 for v in initial.values()),len(border)) == (63,28,32)
    for sequence in (word, "".join(RULE[int(c)] for c in word)):
        assert all(sequence != sequence[j:] + sequence[:j] for j in range(1,220))
    assert [int(word[i]) for i in (0,20,44,110)] == [2,3,1,3]
    blocks()
    other, _ = figure(0)
    assert all(factors(word,i) == factors(other,i) for i in range(1,6))
    assert factors(word,6)-factors(other,6) == {"054540","354545"}
    assert factors(other,6)-factors(word,6) == {"054545","354540"}
    assert word[104:110] == "054540" and other[86:92] == "354540"
    assert word not in other*2
    for w in (word, other):
        assert [w.count(str(i)) for i in range(6)] == [50,43,38,32,32,25]
    matches = [sum(a == b for a,b in zip(word, other[j:]+other[:j])) for j in range(220)]
    assert max(matches) == 125 and matches.index(125) == 202
    page = (ROOT/"llrlrl.html").read_text()
    assert f'const blankWord="{word}";' in page and f'const figureWord="{other}";' in page
    k,i = divmod(10**10-CLOCKS[2],220)
    x,y,h,c = trace[i]
    assert (k,i,x-2*k,y+2*k,h,c) == (40562014,170,-81124738,81124630,0,3)
    record = next(r for r in json.loads((DATA/"proof-records.json").read_text()) if r["rule"]==RULE)
    assert record["trace_sha256"] == hashlib.sha256(TRACE.read_bytes()).hexdigest()
    with (DATA/"highways.csv").open() as f:
        row = next(r for r in csv.DictReader(f) if r["rule"]==RULE)
    assert [int(row[k]) for k in ("path_onset","pose_onset","full_onset")] == CLOCKS
    if replay:
        result = subprocess.run([str(replay.resolve()), RULE, "220", "-2", "2", str(CLOCKS[-1])],
                                capture_output=True, check=True)
        assert result.stdout == TRACE.read_bytes()
        assert result.stderr.decode().split() == ["onsets", *map(str,CLOCKS)]
        print("Blank prefix, future rays, three earliest clocks and all 220 rows reproduced.")
    else:
        print("Local check only. Add --replay for the blank prefix and its forward clearance.")
    print("63 sites, 31 overlaps, 32 leading blanks. Figure 14 blocks and n=0..4 passed.")
    print("Distinct cyclic traces. At 10^10: (-81124738,81124630), N, read 3.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="compiled tools/replay.cpp")
    verify(parser.parse_args().replay)
