# LLRLRRLRLLRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c432cfcd0212b6aa7924.html#t-3af3ded15181941f3a8d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRLRRLL and one period](../../images/LLRLRRLRLLRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 843,788,654 | 843,788,655 | 843,788,655 | 464 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRLRRLL.lean) proves continuation given the entrance at move 843,788,655. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRLRRLL/highway`, `LLRLRRLRLLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRLRRLL 464 2 2 843788655
```
<!-- /claim-evidence -->
