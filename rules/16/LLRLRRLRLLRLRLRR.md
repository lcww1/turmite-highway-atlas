# LLRLRRLRLLRLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/594e72f60b9b268ae85a.html#t-6bd3f1b1c776ff9e08dc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRLRLRR and one period](../../images/LLRLRRLRLLRLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 344,267,003 | 344,267,004 | 344,267,005 | 152 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRLRLRR.lean) proves continuation given the entrance at move 344,267,005. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRLRLRR/highway`, `LLRLRRLRLLRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRLRLRR 152 -2 -2 344267005
```
<!-- /claim-evidence -->
