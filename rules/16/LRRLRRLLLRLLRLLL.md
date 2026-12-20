# LRRLRRLLLRLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRLLLRLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-22ea81f64b8caf58f6bf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRRLLLRLLRLLL and one period](../../images/LRRLRRLLLRLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 143,589,771 | 143,589,772 | 143,589,773 | 184 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRRLLLRLLRLLL.lean) proves continuation given the entrance at move 143,589,773. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRLLLRLLRLLL/highway`, `LRRLRRLLLRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRLLLRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LRRLRRLLLRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRLLLRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRLLLRLLRLLL 184 -2 -2 143589773
```
<!-- /claim-evidence -->
