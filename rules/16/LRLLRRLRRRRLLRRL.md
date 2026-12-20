# LRLLRRLRRRRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/82fe3b7963e03c0e078e.html#t-4b6f0ba8e114a4bd216d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRRRRLLRRL and one period](../../images/LRLLRRLRRRRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 545,834,848 | 545,834,849 | 545,834,864 | 780 | (-6, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRRRRLLRRL.lean) proves continuation given the entrance at move 545,834,864. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRLLRRL/highway`, `LRLLRRLRRRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRLLRRL 780 -6 -2 545834864
```
<!-- /claim-evidence -->
