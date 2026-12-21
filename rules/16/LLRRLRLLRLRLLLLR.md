# LLRRLRLLRLRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRLRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/731c87708124e69acfab.html#t-7c3e126f5d44079f837e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLRLRLLLLR and one period](../../images/LLRRLRLLRLRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,354,343,861 | 4,354,343,862 | 4,354,343,863 | 196 | (+2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLLRLRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLRLRLLLLR.lean) proves continuation given the entrance at move 4,354,343,863. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRLRLLLLR/highway`, `LLRRLRLLRLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRLRLLLLR 196 2 0 4354343863
```
<!-- /claim-evidence -->
