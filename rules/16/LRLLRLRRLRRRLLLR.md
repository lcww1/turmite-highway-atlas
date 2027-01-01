# LRLLRLRRLRRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLRRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d32f6aec59fccbeab40f.html#t-c097349627953cd4ab4c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLRRRLLLR and one period](../../images/LRLLRLRRLRRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 14,442,187,317 | 14,442,187,318 | 14,442,187,318 | 664 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRRLRRRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLRRRLLLR.lean) proves continuation given the entrance at move 14,442,187,318. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLRRRLLLR/highway`, `LRLLRLRRLRRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLRRRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLRRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLRRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLRRRLLLR 664 -4 4 14442187318
```
<!-- /claim-evidence -->
