# LRLLRLRRLRLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLRLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9ff9e5b13a73a8cd3c59.html#t-323e164f50550d8194fd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLRLLLRRR and one period](../../images/LRLLRLRRLRLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 210,127,532 | 210,127,533 | 210,127,568 | 212 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLRLLLRRR.lean) proves continuation given the entrance at move 210,127,568. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLRLLLRRR/highway`, `LRLLRLRRLRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLRLLLRRR 212 -2 2 210127568
```
<!-- /claim-evidence -->
