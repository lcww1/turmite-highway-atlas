# LRLLRRLRRRRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/82fe3b7963e03c0e078e.html#t-8f3f20f07a080d5ecf30) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRRRRRRLLL and one period](../../images/LRLLRRLRRRRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 852,430,059 | 852,430,060 | 852,430,061 | 732 | (+6, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRRRRRRLLL.lean) proves continuation given the entrance at move 852,430,061. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRRRLLL/highway`, `LRLLRRLRRRRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRRRLLL 732 6 2 852430061
```
<!-- /claim-evidence -->
