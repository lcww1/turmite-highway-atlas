# LRLLRLRRLRRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLRRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5eb039bd7070ecfc6b8f.html#t-3969b879e65a970e05f8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLRRRRLLL and one period](../../images/LRLLRLRRLRRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,989,822,894 | 4,989,822,895 | 4,989,822,921 | 296 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRRLRRRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLRRRRLLL.lean) proves continuation given the entrance at move 4,989,822,921. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLRRRRLLL/highway`, `LRLLRLRRLRRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLRRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLRRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLRRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLRRRRLLL 296 2 -2 4989822921
```
<!-- /claim-evidence -->
