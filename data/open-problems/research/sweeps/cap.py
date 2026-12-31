"""Check the two possible n-2 rows and the sufficient gate caps for the sweeps."""
from itertools import product

RULE = "LLRLRRLL"
ENTRY, S, T = "AADBBBEC", "AACC", "AABDBBCBDDDC"


def require(ok):
    if not ok:
        raise ValueError("cap mismatch")


def walk(grid, p, h, tape):
    for c in tape:
        if p in grid:
            require(grid[p] == c)
        grid[p] = chr(ord(c)+1)
        h *= 1j if RULE[ord(c)-65] == "L" else -1j
        p += h
    return p, h


def sweep(grid, p, u):
    tape = ENTRY + "".join(S if j == "S" else T for j in u) + "A"
    end, h = walk(grid, p, 1j, tape)
    require(h == -1)
    return end


def test(u, extra):
    # Previous sweep starts at the origin, new sweep at (1,1).
    grid = {}
    left, right = -2*len(u)-3, 1
    require(sweep(grid, 0, u) == left)
    require(walk(grid, left, -1, ENTRY[:7]) == (left+1-2j, -1j))
    if extra:
        require(walk(grid, left-1j, 1j, "CF") == (left+1-2j, -1j))
    require(walk(grid, right-1j, 1j, "ACCA") == (right+1j, 1j))
    v = u.translate(str.maketrans("ST", "TS")) + "S"
    require(sweep(grid, right+1j, v) == left-1+1j)
    row = "".join(grid.get(x-1j, "A") for x in range(left-1, right+2))
    expected = "A" + ("DG" if extra else "CF") + (right-left-4)*"E" + "FDBA"
    require(row == expected)
    p, h = walk(grid, left-1+1j, -1, ENTRY[:7])
    require((p,h) == (left-1j, -1j))
    if extra:
        require(walk(grid, p, h, "DG") == (left+1, 1j))
        return
    require(walk(grid, p, h, "CA") == (left-1-2j, -1j))
    require(walk(grid, left-1j, 1j, "DB") == (left-1-2j, -1j))
    require(walk(grid, left-1j, 1j, "EF") == (left+1-2j, -1j))
    for x in range(left+2, right-2, 2):
        for tape in ("EE", "FF"):
            require(walk(grid, x-1j, 1j, tape) == (x+1-2j, -1j))
    require(walk(grid, right-1j, 1j, "BD") == (right-1-2j, -1j))
    require(walk(grid, right-1j, 1j, "CAACCA") == (right+1+2j, 1j))
    require(sweep(grid, right+1+2j, u+"TS") == left-2+2j)


for m in range(11):
    for word in product("ST", repeat=m):
        for optional in (False, True):
            test("".join(word), optional)
print("checked 2047 piece words with both left variants and the safe gate caps")

# The upper three rows alone cannot enforce their own preservation.
# Translate (L,n) to the origin. Two lower cells are set to A and C.
for word in ("LLRLRRLLLRLLLLLLLLLRL", "LLRLRRLLLRLLLLRRLLLRR"):
    RULE = word
    lower = {-2j:"C", 1-2j:"F", -1-2j:"A", -1-3j:"A", -3j:"A", 1-3j:"C"}
    require(walk(lower, -2j, -1j, "CAAADBBBEFCCFG") == (1-1j, 1j))
print("both prepared counterexamples checked")
