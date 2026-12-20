# LLLLLRLRLLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLRLLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-50bd096b44e07fd082ce) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLRLLRLLRRL and one period](../../images/LLLLLRLRLLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 580,981,562 | 580,981,563 | 580,981,651 | 202 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLRLLRLLRRL.lean) proves continuation given the entrance at move 580,981,651. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLRLLRLLRRL/highway`, `LLLLLRLRLLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLRLLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLRLLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLRLLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLRLLRLLRRL 202 1 1 580981651
```
<!-- /claim-evidence -->
