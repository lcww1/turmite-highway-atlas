# LLRLRLLRLRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/74f1a31bf15447373dc5.html#t-35894570b48ce3bdb35f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLRLLLLRR and one period](../../images/LLRLRLLRLRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 330,608,976 | 330,608,977 | 330,608,977 | 212 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLRLLLLRR.lean) proves continuation given the entrance at move 330,608,977. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRLLLLRR/highway`, `LLRLRLLRLRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRLLLLRR 212 -2 2 330608977
```
<!-- /claim-evidence -->
