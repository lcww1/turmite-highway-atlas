# LRLLRLRRLRLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLRLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9ff9e5b13a73a8cd3c59.html#t-f4ddf1dfdda2819f1699) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLRLLLRRL and one period](../../images/LRLLRLRRLRLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 394,861,406 | 394,861,407 | 394,861,408 | 212 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLRLLLRRL.lean) proves continuation given the entrance at move 394,861,408. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLRLLLRRL/highway`, `LRLLRLRRLRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLRLLLRRL 212 2 -2 394861408
```
<!-- /claim-evidence -->
