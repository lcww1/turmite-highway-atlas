# LRRLRLLRRRLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRRLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d684e1e829014643216a.html#t-a303923b890df3eec4c5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRRLLLLLR and one period](../../images/LRRLRLLRRRLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 375,860,454 | 375,860,455 | 375,860,591 | 308 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRRLLLLLR.lean) proves continuation given the entrance at move 375,860,591. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRRLLLLLR/highway`, `LRRLRLLRRRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRRLLLLLR 308 -2 -2 375860591
```
<!-- /claim-evidence -->
