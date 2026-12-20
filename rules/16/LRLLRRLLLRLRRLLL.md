# LRLLRRLLLRLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLLRLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/95fb1d09e6508bac03f1.html#t-67c9fddf88db31d60c21) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLLRLRRLLL and one period](../../images/LRLLRRLLLRLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 260,765,772 | 260,765,773 | 260,765,776 | 236 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLLRLRRLLL.lean) proves continuation given the entrance at move 260,765,776. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLLRLRRLLL/highway`, `LRLLRRLLLRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLLRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLLRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLLRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLLRLRRLLL 236 -2 2 260765776
```
<!-- /claim-evidence -->
