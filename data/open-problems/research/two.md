# LLRRL needs two exceptional trips

[Register](../../../OPEN_PROBLEMS.md) · [Three-level construction](seams.md) · [Four-level calculation](four.md)

For the north-facing blank walk, fix either the maximum norm of the active face or one signed coordinate. Let m ≥ 3 and suppose the walk reaches m+1. **Between the first visits to m and m+1 there are at least two exceptional trips.**

Here a trip leaves level C = m−2 for m−3 and ends at the next visit to C. It is exceptional unless it crosses the very same edge on the way out and back with prior colours 2 and 3 respectively. A trip can return to its starting face and still count. No lower bound on net displacement follows. For m ≥ 4, if the walk avoids m−4, at least two trips must change C faces by the [one-face argument](seams.md#a-stronger-statement-about-the-return).

## What to keep below C

Use the geometry, initial conditions, port orders and source convention of the [three-level proof](seams.md). Retain the parity of the number of marked inward edges at each C. At the start this equals the parity of the listed marks at that face, since C is inactive and away from home. Afterwards store the inward parity separately. A change to a listed edge alone does not affect it.

Assume there is at most one exceptional trip. In an ordinary passage through the hidden inward block, each trip on 2 retraces on 3. All such trips leave the marks unchanged at the end. A nonswitching read from either side also preserves the mark. If the stored parity is odd, some hidden edge is marked. A complete ordinary passage is then impossible, as scanning that edge on 3 would start an exceptional trip. If the parity is even, permit unlimited ordinary passages.

In addition the checker allows one interruption at any hidden block, even if its parity is odd. Stop the sending tile, toggle its stored parity and record a send. Restart at a C face with a receive, toggling that face's stored parity. The destination may be anywhere, including the same tile, in which case the two toggles cancel. Only the departure and return of the exceptional trip change boundary marks. The walk below C cannot change any listed edge.

The restarted scan begins at the **first outward port**. In the actual walk it resumes after the return edge. Any remaining inward ports must be passed without a second exception, so those scans can be omitted. The receiver thus need not pass a full inward block before restarting. This works even if the return leaves the receiver with odd hidden parity. Any subsequent full passage is again subject to the parity restriction.

## Finite test

The [checker](two.py) records up to ten handoffs per cut. Stop at the first attempted eleventh handoff or the opening of m+1. The sender records the attempt without appending it, so the words already agree on both sides. A trip below C cannot be interrupted by either event. If the one exception would occur later, the prefix has no sends or receives.

Each tile carries three single-use bits, 1 for the source, 2 for a send and 4 for a receive. Any combination is allowed, including on the terminal tile. A receive can be the first input to an inactive tile or can follow any exit. Tile sets 0–7 contain inactive endpoints, 8–15 contain openings and 16–23 contain overflow attempts, in order of the bit mask. Each label starts with the outward colour plus three times the inward mark bit, with the source adjustment from the earlier proof.

Take each terminal edge and search back from its right label to its left through inactive tiles, forbidding repeated bits. Accept total mask 1 or 7. Global timing, the relative positions of send and receive, and even their chronological order across tiles are relaxed. For a signed coordinate, close the finite strip at unused blank labels as before. Any actual stopped history under the assumption would be accepted.

[Replay](two.txt) finds no such closed walk. This proves the claim. An earlier cutoff of eight does admit a compatible terminal in this relaxation. That control need not describe a real orbit. The two internal loop guards abort the whole calculation on exhaustion. Neither guard discards a branch.

```sh
python3 -B two.py | diff -u two.txt -
python3 -B trips.py | diff -u trips.csv -
```

The independent [million-move replay](trips.csv) has at least 11 exceptional trips in each of its 54 completed intervals. Only the lower bound of two has been established here for all m. Independent JavaScript and Python enumerations agreed on the 24 table sizes for each geometry at ten. Claude Code and agy reviewed the handling of hidden marks, partial blocks and coincident roles. The calculation has no Lean formalisation here.
