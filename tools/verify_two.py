#!/usr/bin/env python3
"""Independently reproduce two period-18 examples from Turmite Highway Atlas v1.48.0.

    python3 tools/verify_two.py
    python3 tools/verify_two.py /path/to/turmite-highway-atlas

Uses only the Python standard library. With a checkout, also compares both CSV
files directly. No network calls, writes or imported atlas code. The reference
digests are for the published physical traces at commit
613461e3253d3339e61221ae3bad522451c945c9 in github.com/lcww1/turmite-highway-atlas.
This example checks the two literal words only, with drift (-1, -1).
"""
import argparse
import hashlib
from pathlib import Path

P = 18
MOVES = ((0, 1), (1, 0), (0, -1), (-1, 0))  # north, east, south, west
CASES = {
    "LLR": ((38, 39, 39), "cf7e920e757b42692d31383014dd36c8bb791fce2a0d64c8994ddba5c42d2145"),
    "LLRLLR": ((38, 39, 55), "c466b07b55b805ffefa0f6542be7c35f13cdb94b9a1f9078cacf71db88a612cb"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def blank_walk(word, start):
    """Record pre-departure events and sparse colour maps at start and start+P."""
    x = y = heading = 0
    board, events = {}, []
    for t in range(start + P + 1):
        if t == start:
            before = board.copy()
        old = board.get((x, y), 0)
        events.append((x, y, heading, old))
        if t == start + P:
            break
        heading = (heading + (1 if word[old] == "R" else -1)) % 4
        new = (old + 1) % len(word)
        if new:
            board[x, y] = new
        else:
            board.pop((x, y), None)
        dx, dy = MOVES[heading]
        x, y = x + dx, y + dy
    return events, before, board


def forward_ray_check(events, before, after):
    """Check the read region for the fixed translation D = (-1, -1)."""
    block = events[-P-1:-1]
    x, y, h, _ = block[0]
    if events[-1][:3] != (x - 1, y - 1, h):
        return "pose mismatch"
    # R is the union of z + kD, k >= 0, for all departure cells z in the block.
    # We need before[u] == after[u+D] on R. Outside the finite set below both
    # values vanish. Since R+D is contained in R, replaying the same writes
    # preserves this translated equality for the following block, inductively.
    possible = set(before) | {(a + 1, b + 1) for a, b in after}
    for a, b in possible:
        if any(x - a == y - b >= 0 for x, y, _, _ in block):
            if before.get((a, b), 0) != after.get((a - 1, b - 1), 0):
                return "ray mismatch"
    return "ok"


def check(word, expected, digest, checkout):
    start = expected[2]
    events, before, after = blank_walk(word, start)
    require(forward_ray_check(events, before, after) == "ok", word + " failed propagation")
    # A lag q with horizontal drift d would give 18*d = -q by comparing
    # translations over 18*q moves. Thus every possible lag is a multiple of 18.
    # For each observable, locate its final mismatch before the certified tail.
    clocks = [0, 0, 0]
    for t in range(start):
        x, y, h, old = events[t]
        translated = (x - 1, y - 1, h, old)
        for i, size in enumerate((2, 3, 4)):
            if translated[:size] != events[t + P][:size]:
                clocks[i] = t + 1
    require(tuple(clocks) == expected, f"{word} yielded {clocks}")
    rows = ["phase,x,y,incoming_heading,read"]
    for phase, event in enumerate(events[start:start + P]):
        rows.append(",".join(map(str, (phase, *event))))
    trace = ("\n".join(rows) + "\n").encode("ascii")
    require(hashlib.sha256(trace).hexdigest() == digest, word + " trace hash mismatch")
    if checkout is not None:
        source = checkout / "data" / "traces" / (word + ".csv")
        require(trace == source.read_bytes(), f"{source} differs")
    print(f"{word:6}  path {clocks[0]}  pose {clocks[1]}  read {clocks[2]}  trace OK")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, nargs="?")
    args = parser.parse_args()
    for word, (clocks, digest) in CASES.items():
        check(word, clocks, digest, args.checkout)
    result = forward_ray_check(*blank_walk("LLRLLR", 54))
    require(result == "ray mismatch", f"unexpected negative-control result: {result}")
    print("LLRLLR at move 54 closes in pose but fails the forward-ray check, as expected.")


if __name__ == "__main__":
    main()
