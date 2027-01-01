# LLLRLRRRLRLLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRLRLLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/50c60abd669dd23af777.html#t-a8bc9baab0b574332f16) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRRLRLLLLLL and one period](../../images/LLLRLRRRLRLLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 45,318,063,368 | 45,318,063,369 | 45,318,063,630 | 280 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRRLRLLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRRLRLLLLLL.lean) proves continuation given the entrance at move 45,318,063,630. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRLRLLLLLL/highway`, `LLLRLRRRLRLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRLRLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRLRLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRLRLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRLRLLLLLL 280 -2 2 45318063630
```
<!-- /claim-evidence -->
