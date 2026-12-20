# LRLLRLRLRRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRLRRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7651dbdf829a113adb66.html#t-ef93fc09b719741c9427) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRLRRLRRLLR and one period](../../images/LRLLRLRLRRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 186,482,953 | 186,482,954 | 186,482,955 | 3,736 | (-20, +12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRLRRLRRLLR.lean) proves continuation given the entrance at move 186,482,955. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRLRRLRRLLR/highway`, `LRLLRLRLRRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRLRRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRLRRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRLRRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRLRRLRRLLR 3736 -20 12 186482955
```
<!-- /claim-evidence -->
