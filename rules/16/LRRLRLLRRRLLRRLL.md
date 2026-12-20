# LRRLRLLRRRLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRRLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ea8d9adb97642131f96c.html#t-50122d0544bfe6bccf43) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRRLLRRLL and one period](../../images/LRRLRLLRRRLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 352,338,831 | 352,338,832 | 352,338,836 | 240 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRRLLRRLL.lean) proves continuation given the entrance at move 352,338,836. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRRLLRRLL/highway`, `LRRLRLLRRRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRRLLRRLL 240 -2 2 352338836
```
<!-- /claim-evidence -->
