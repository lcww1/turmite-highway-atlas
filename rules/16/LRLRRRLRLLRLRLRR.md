# LRLRRRLRLLRLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLLRLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/aa7751538dd923334153.html#t-2ba5420aadc056c827e8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRLLRLRLRR and one period](../../images/LRLRRRLRLLRLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 7,814,846,015 | 7,814,846,016 | 7,814,846,379 | 696 | (-2, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRLLRLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRLLRLRLRR.lean) proves continuation given the entrance at move 7,814,846,379. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLLRLRLRR/highway`, `LRLRRRLRLLRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLLRLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLLRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLLRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLLRLRLRR 696 -2 -6 7814846379
```
<!-- /claim-evidence -->
