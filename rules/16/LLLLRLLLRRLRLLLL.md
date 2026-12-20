# LLLLRLLLRRLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRRLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c538872ead0e1168a9da.html#t-10ce8a25349421ce004a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRRLRLLLL and one period](../../images/LLLLRLLLRRLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 450,059,693 | 450,059,694 | 450,059,694 | 528 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRRLRLLLL.lean) proves continuation given the entrance at move 450,059,694. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRRLRLLLL/highway`, `LLLLRLLLRRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRRLRLLLL 528 -2 2 450059694
```
<!-- /claim-evidence -->
