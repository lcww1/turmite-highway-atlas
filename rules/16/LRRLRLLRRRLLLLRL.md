# LRRLRLLRRRLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRRLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ea8d9adb97642131f96c.html#t-6cc15447e6bef7c6a33f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRRLLLLRL and one period](../../images/LRRLRLLRRRLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,788,007,762 | 2,788,007,763 | 2,788,007,767 | 236 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLLRRRLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRRLLLLRL.lean) proves continuation given the entrance at move 2,788,007,767. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRRLLLLRL/highway`, `LRRLRLLRRRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRRLLLLRL 236 2 2 2788007767
```
<!-- /claim-evidence -->
