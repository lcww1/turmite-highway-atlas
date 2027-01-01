# LRLRLLRLRLRLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLRLRLRLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cb5369b1ee5d715affbe.html#t-40b7ad04eb7e533b7e95) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLRLRLRLRLRR and one period](../../images/LRLRLLRLRLRLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 73,186,421,217 | 73,186,421,218 | 73,186,421,218 | 380 | (+4, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLRLRLRLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLRLRLRLRLRR.lean) proves continuation given the entrance at move 73,186,421,218. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLRLRLRLRLRR/highway`, `LRLRLLRLRLRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLRLRLRLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLRLRLRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLRLRLRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLRLRLRLRLRR 380 4 0 73186421218
```
<!-- /claim-evidence -->
