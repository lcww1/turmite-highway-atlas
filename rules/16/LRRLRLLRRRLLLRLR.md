# LRRLRLLRRRLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRRLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ea8d9adb97642131f96c.html#t-6cc15447e6bef7c6a33f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRRLLLRLR and one period](../../images/LRRLRLLRRRLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,282,079,897 | 4,282,079,898 | 4,282,079,902 | 236 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLLRRRLLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRRLLLRLR.lean) proves continuation given the entrance at move 4,282,079,902. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRRLLLRLR/highway`, `LRRLRLLRRRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRRLLLRLR 236 2 -2 4282079902
```
<!-- /claim-evidence -->
