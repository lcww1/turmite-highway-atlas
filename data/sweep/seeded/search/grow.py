from pathlib import Path
from splice import rows, stats
import joinrows as jr
import subprocess, sys

P = "LLRLRRLLL"
jr.PREFIX = P


def joins(known, prev, span, budget, tag):
    size = len(known)
    text = [str(size)]
    for z in known:
        text.append(" ".join(map(str, [len(z), z[0][1], *(x for x, h in z)])))
    todo = [
        f"0 {i} {j}"
        for i, p in enumerate(known)
        for j, q in enumerate(known)
        if (p[0][1] ^ q[0][1]) == span % 2 and max(i, j) >= prev
    ]
    text.append(str(len(todo)))
    text += todo
    save = Path(tag)
    if save.exists():
        output = save.read_text().splitlines()
    else:
        print("Searching", tag, size, prev, len(todo), flush=True)
        raw = subprocess.check_output(
            ["./bridge", P, str(span), str(budget), "0", "0"],
            input="\n".join(text) + "\n",
            text=True,
        )
        save.write_text(raw)
        output = raw.splitlines()
    assert int(output[-1].split()[3]) == len(todo) and int(output[-1].split()[4]) == 0
    print("Finished", tag, len(output) - 1, output[-1], flush=True)
    for line in output[:-1]:
        head, *sections = line.split(" |")
        assert len(sections) == span - 1
        for s in sections:
            md = list(map(int, s.split()))
            sig = tuple((a - md[0], b) for a, b in zip(md[0::2], md[1::2]))
            if sig not in known:
                known.append(sig)


def grow(rounds=1):
    links = jr.graph(rows(Path("family.csv")), 1)
    known = [i for i in links if i != -1]
    prev = 0
    prev3 = 0
    step = 0
    for turn in range(rounds + 1):
        while len(known) > prev:
            assert len(known) < 1200
            size = len(known)
            for i, a in enumerate(known):
                for j, b in enumerate(known):
                    if a[0][1] == b[0][1] or max(i, j) < prev:
                        continue
                    for entry in jr.joins(a, b):
                        links[a].setdefault(entry, ("new", step, turn))
            stats(links)
            joins(known, prev, 2, 5000000, "mid" + str(step))
            step += 1
            prev = size
        if turn == rounds:
            break
        size = len(known)
        joins(known, prev3, 3, 5000000, "tri" + str(turn))
        if len(known) == size:
            break
        prev3 = size
    return links


if __name__ == "__main__":
    grow(int(sys.argv[1]))
