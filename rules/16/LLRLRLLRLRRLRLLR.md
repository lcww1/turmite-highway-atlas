# LLRLRLLRLRRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8da8a6bc361b6a7dddbc.html#t-187ba9ddbaca0ce9856a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLRRLRLLR and one period](../../images/LLRLRLLRLRRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 954,102,803 | 954,102,804 | 954,102,808 | 220 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLRRLRLLR.lean) proves continuation given the entrance at move 954,102,808. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRRLRLLR/highway`, `LLRLRLLRLRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRRLRLLR 220 -2 -2 954102808
```
<!-- /claim-evidence -->
