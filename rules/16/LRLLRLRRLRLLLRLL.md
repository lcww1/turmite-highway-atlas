# LRLLRLRRLRLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLRLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9ff9e5b13a73a8cd3c59.html#t-5ecf267e28d51849a32c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLRLLLRLL and one period](../../images/LRLLRLRRLRLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 132,180,972 | 132,180,973 | 132,181,200 | 232 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLRLLLRLL.lean) proves continuation given the entrance at move 132,181,200. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLRLLLRLL/highway`, `LRLLRLRRLRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLRLLLRLL 232 -2 2 132181200
```
<!-- /claim-evidence -->
