# LRLLRLRLLRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRLLRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fbc764e4e9078d53a788.html#t-7974f378eae3853da4ec) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRLLRRRLLLL and one period](../../images/LRLLRLRLLRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 192,966,743 | 192,966,744 | 192,966,744 | 1,610 | (-5, -11) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRLLRRRLLLL.lean) proves continuation given the entrance at move 192,966,744. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRLLRRRLLLL/highway`, `LRLLRLRLLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRLLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRLLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRLLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRLLRRRLLLL 1610 -5 -11 192966744
```
<!-- /claim-evidence -->
