# LLRLRLLLLRLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLRLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8a7e7d218000982353e2.html#t-61d8c47ced7dcd458541) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLRLRRLRR and one period](../../images/LLRLRLLLLRLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,305,979,675 | 2,305,979,676 | 2,305,979,676 | 8,148 | (-26, -26) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLLRLRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLRLRRLRR.lean) proves continuation given the entrance at move 2,305,979,676. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLRLRRLRR/highway`, `LLRLRLLLLRLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLRLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLRLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLRLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLRLRRLRR 8148 -26 -26 2305979676
```
<!-- /claim-evidence -->
