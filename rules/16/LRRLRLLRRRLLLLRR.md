# LRRLRLLRRRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d684e1e829014643216a.html#t-655eb6db395be3d21ee6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRRLLLLRR and one period](../../images/LRRLRLLRRRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 570,873,734 | 570,873,735 | 570,874,005 | 284 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRRLLLLRR.lean) proves continuation given the entrance at move 570,874,005. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRRLLLLRR/highway`, `LRRLRLLRRRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRRLLLLRR 284 -2 2 570874005
```
<!-- /claim-evidence -->
