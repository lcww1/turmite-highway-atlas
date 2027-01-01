# LRLRLLLLRLRLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLLRLRLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d08833ea20ec9a394d7e.html#t-88418b07949719a5eccf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLLRLRLRRLR and one period](../../images/LRLRLLLLRLRLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 29,041,257,397 | 29,041,257,398 | 29,041,257,617 | 224 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLLRLRLRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLLRLRLRRLR.lean) proves continuation given the entrance at move 29,041,257,617. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLLRLRLRRLR/highway`, `LRLRLLLLRLRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLLRLRLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLLRLRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLLRLRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLLRLRLRRLR 224 -2 2 29041257617
```
<!-- /claim-evidence -->
