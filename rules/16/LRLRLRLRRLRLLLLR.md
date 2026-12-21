# LRLRLRLRRLRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2384711591cbaffc10c2.html#t-ea2d2025baae9d865bb7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRLRLLLLR and one period](../../images/LRLRLRLRRLRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,177,413,254 | 1,177,413,255 | 1,177,413,255 | 1,132 | (+8, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRRLRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRLRLLLLR.lean) proves continuation given the entrance at move 1,177,413,255. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRLLLLR/highway`, `LRLRLRLRRLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRLLLLR 1132 8 -12 1177413255
```
<!-- /claim-evidence -->
