# LRLLRRLLLRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLLRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/95fb1d09e6508bac03f1.html#t-49d197bfee6854daab8f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLLRLRRLLR and one period](../../images/LRLLRRLLLRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 822,711,328 | 822,711,329 | 822,711,330 | 236 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLLRLRRLLR.lean) proves continuation given the entrance at move 822,711,330. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLLRLRRLLR/highway`, `LRLLRRLLLRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLLRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLLRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLLRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLLRLRRLLR 236 -2 -2 822711330
```
<!-- /claim-evidence -->
