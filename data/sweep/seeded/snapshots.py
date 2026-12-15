"""Optional validation using a separate copy of the native bridge. No history inference."""

import sys, time, csv, hashlib
from pathlib import Path
import family as F

root, work, report = map(lambda p: Path(p).resolve(), sys.argv[1:])
sys.path.insert(0, str(root / "src"))
import bridge as br


def hashfile(file):
    return hashlib.sha256(Path(file).read_bytes()).hexdigest()


assert __debug__ and br.DEFAULT_GOLLY_VERSION == "5.0"
assert (
    hashfile(br.__file__)
    == "70103084b4e97f924ac3c6d4ef493f5ce0e7e7d6d4a4d5cfc2eff81a581bd486"
)
assert (
    hashfile(br.BGOLLY)
    == "c63c713f83ad3a605ac09d1ae826f448fb6460ae584f568c05b89438db3551b9"
)
work.mkdir()
data = F.templates()
examples = [
    (n, p, z, ex)
    for n, p, z, ex in [
        (0, 0, 0, 0),
        (0, 1, 0, 0),
        (1, 0, 4, 0),
        (1, 1, 3, 0),
        (2, 0, 15, 0),
        (3, 1, 79, 0),
        (4, 0, 123, 0),
        (5, 0, 1021, 0),
        (12, 0, 57839, 0),
        (13, 1, 123123, 0),
        (20, 0, 123456789, 0),
        (27, 1, 1800000007, 0),
        (0, 0, 39, 1),
        (2, 1, 8191, 1),
        (6, 0, 39071394, 1),
        (11, 1, 13372111, 1),
    ]
]
with report.open("x") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(
        "word n p index extra period seed_sites clock x y heading nonzero seed_sha256 agreed_sha256".split()
    )
    for word in ("LLRLRRL", "LLRLRRLL"):
        for j, (n, p, idx, ex) in enumerate(examples):
            q = F.witness(F.compose(data, n, p, idx, ex), word)
            path = work / f"{word}-{j}"
            board = {(x, y): v for x, y, v in q["cells"]}
            x = y = d = t = 0

            def snapshot():
                return br.normalise(
                    dict(
                        format=br.FORMAT,
                        rule=word,
                        step=t,
                        head=[x, y, d, 1],
                        cells=[[u, v, c] for (u, v), c in board.items() if c],
                    )
                )

            seed = snapshot()
            clocks = [q["period"] - 1, q["period"] + 1, q["period"] * 3]
            while br.pressure() not in (None, 1):
                time.sleep(5)
            res, rt = br.run_cpu(seed, clocks, path)
            assert res["status"] == "PASS"
            for stop, r in zip(clocks, rt, strict=True):
                while t < stop:
                    c = board.get((x, y), 0)
                    assert c == q["reads"][t % q["period"]]
                    board[x, y] = (c + 1) % len(word)
                    d = (d + (1 if word[c] == "R" else -1)) % 4
                    x += F.DX[d]
                    y += F.DY[d]
                    t += 1
                expected = snapshot()
                assert r["state"] == expected
                while br.pressure() not in (None, 1):
                    time.sleep(5)
                status, actual = br.run_golly(seed, t, path, label=f"g{t}")
                assert status["status"] == "PASS" and expected == actual
                out.writerow(
                    [
                        word,
                        n,
                        p,
                        idx,
                        ex,
                        q["period"],
                        len(q["cells"]),
                        t,
                        x,
                        y,
                        d,
                        len(actual["cells"]),
                        br.digest(seed),
                        br.digest(expected),
                    ]
                )
                f.flush()
print("All", len(examples) * 6, "exact endpoint comparisons passed.")
