# LRLLRLRLLLLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRLLLLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/87c04363b3d993ebae22.html#t-a107758f223b11ac6cc5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRLLLLRLLRR and one period](../../images/LRLLRLRLLLLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,766,917,681 | 1,766,917,682 | 1,766,917,682 | 540 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRLLLLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRLLLLRLLRR.lean) proves continuation given the entrance at move 1,766,917,682. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRLLLLRLLRR/highway`, `LRLLRLRLLLLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRLLLLRLLRR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRLLLLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRLLLLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRLLLLRLLRR 540 4 -4 1766917682
```
<!-- /claim-evidence -->
