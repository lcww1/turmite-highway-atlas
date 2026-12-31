"""Exact site requirements of a sweep, using the shared first five rule letters."""
from itertools import product
from pathlib import Path

ENTRY, S, T = "AADBBBEC", "AACC", "AABDBBCBDDDC"
HERE = Path(__file__).resolve().parent


def need(ok, message):
    if not ok:
        raise ValueError(message)


def trace(tape, heading=0):
    x = y = 0
    sites = {}
    for a in tape:
        chain = sites.get((x, y), "")
        if chain:
            need(ord(a) == ord(chain[-1])+1, (a, x, y))
        sites[x, y] = chain + a
        heading = (heading + (1 if "LLRLR"[ord(a)-65] == "R" else -1)) % 4
        x += (0, 1, 0, -1)[heading]
        y += (1, 0, -1, 0)[heading]
    return sites, (x, y, heading)


def units(i, n):
    p = (HERE / f"prefix{i}.txt").read_text().split()[n % 2]
    need(p.startswith(ENTRY), p)
    code = p[len(ENTRY):].replace(T, "T").replace(S, "S")
    need(set(code) <= {"S", "T"}, code)
    return code + "TS" * (n//2 - (1 if i == 1 else 30))


def passage(i, n):
    code = units(i, n)
    right = n if i == 1 else n+20
    left = -n if i == 1 else 86-n
    tape = ENTRY + "".join(S if u == "S" else T for u in code) + "A"
    sites, end = trace(tape)
    need(end == (left-right-1, 0, 3), end)
    need(all(left-right <= x <= 0 and -2 <= y <= 0 and (y or c[0] == "A")
             for (x, y), c in sites.items()), n)
    return {(x+right, y+n): c for (x, y), c in sites.items()}


for tape, required in [
    (ENTRY, {(0,0):"AB", (-1,0):"AB", (-1,-1):"DE", (0,-1):"B", (-2,-1):"C"}),
    (S, {(0,0):"A", (-1,0):"A", (-1,-1):"C", (-2,-1):"C"}),
    (T, {(0,0):"AB", (-1,0):"AB", (-1,-1):"BCD", (0,-1):"D",
         (-2,-1):"BC", (-2,-2):"D", (-1,-2):"D"})]:
    need(trace(tape) == (required, (-2, 0, 0)), tape)
need(trace(ENTRY[:7], 3) == ({(0,0):"AB", (0,-1):"AB", (1,-1):"DE", (1,0):"B"},
                             (1,-2,2)), "west corner")
for i in (1, 2):
    for n in (400, 401):
        code = units(i, n)
        need(units(i, n+1) == code.translate(str.maketrans("ST", "TS")) + "S", code)
        a, b = passage(i, n), passage(i, n+1)
        left, right = (-n, n) if i == 1 else (86-n, n+20)
        changes = {}
        for pos, c in b.items():
            x, y = pos
            if y == n+1:
                continue
            need(pos in a or (y == n and x in (left-1, right+1)), pos)
            old = chr(ord(a[pos][-1])+1) if pos in a else "A"
            if old != c[0]:
                changes[pos] = old+c[0]
        need(changes == {(left-1,n):"AC", (left,n):"BC", (right,n):"CD",
                         (right+1,n):"AB"}, changes)
        print(i, n, len(code), "units, complement and four boundary changes checked")


def arbitrary_pieces(code):
    """Check a whole update, including the forced corner reads."""
    def run(u):
        return trace(ENTRY + "".join(T if j == "T" else S for j in u) + "A")

    prev, end = run(code)
    width = 2*len(code)+2
    need(end == (-width-1, 0, 3), code)
    after = {k: chr(ord(v[-1])+1) for k, v in prev.items()}
    for (a,b), v in trace(ENTRY[:7], 3)[0].items():
        key = (a-width-1, b)
        need(after.get(key, "A") == v[0], (code, key))
        after[key] = chr(ord(v[-1])+1)
    need(after[0,0] == "C" and (1,0) not in after, code)
    after[0,0] = "D"
    after[1,0] = "B"
    nxt, end = run(code.translate(str.maketrans("ST", "TS")) + "S")
    need(end == (-width-3, 0, 3), code)
    for (a,b), v in nxt.items():
        need(after.get((a+1, b+1), "A") == v[0], (code, a, b))


for length in range(11):
    for word in product("ST", repeat=length):
        arbitrary_pieces("".join(word))
