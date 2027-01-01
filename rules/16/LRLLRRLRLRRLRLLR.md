# LRLLRRLRLRRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLRRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/dedf40a3dfd2017e9730.html#t-004d8dcd984b32993be8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRLRRLRLLR and one period](../../images/LRLLRRLRLRRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 30,848,912,061 | 30,848,912,062 | 30,848,912,264 | 296 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRLRRLRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRLRRLRLLR.lean) proves continuation given the entrance at move 30,848,912,264. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLRRLRLLR/highway`, `LRLLRRLRLRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLRRLRLLR 296 2 -2 30848912264
```
<!-- /claim-evidence -->
