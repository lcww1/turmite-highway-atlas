# LRRRRLRRRLLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ea8d9adb97642131f96c.html#t-ddea617da768228cd0e2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRRLRRRLLRRLRR and one period](../../images/LRRRRLRRRLLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 362,416,942 | 362,416,943 | 362,416,979 | 288 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRRLRRRLLRRLRR.lean) proves continuation given the entrance at move 362,416,979. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLRRLRR/highway`, `LRRRRLRRRLLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLRRLRR` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLRRLRR 288 2 -2 362416979
```
<!-- /claim-evidence -->
