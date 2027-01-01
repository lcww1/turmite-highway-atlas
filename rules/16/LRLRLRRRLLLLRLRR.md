# LRLRLRRRLLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRRLLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b502136522a272c0b15d.html#t-21794320d88d67ea9b19) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRRLLLLRLRR and one period](../../images/LRLRLRRRLLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 64,202,353,139 | 64,202,353,140 | 64,202,353,141 | 8,162 | (-9, +29) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRRLLLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRRLLLLRLRR.lean) proves continuation given the entrance at move 64,202,353,141. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRRLLLLRLRR/highway`, `LRLRLRRRLLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRRLLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRRLLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRRLLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRRLLLLRLRR 8162 -9 29 64202353141
```
<!-- /claim-evidence -->
