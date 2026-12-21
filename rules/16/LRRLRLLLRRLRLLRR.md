# LRRLRLLLRRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLLRRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6bd33817f34a98825345.html#t-3d5a9f8405cb6b62d3e4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLLRRLRLLRR and one period](../../images/LRRLRLLLRRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,695,466,702 | 3,695,466,703 | 3,695,466,703 | 1,492 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLLLRRLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLLRRLRLLRR.lean) proves continuation given the entrance at move 3,695,466,703. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLLRRLRLLRR/highway`, `LRRLRLLLRRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLLRRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLLRRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLLRRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLLRRLRLLRR 1492 8 -8 3695466703
```
<!-- /claim-evidence -->
