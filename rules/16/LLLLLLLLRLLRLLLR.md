# LLLLLLLLRLLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLRLLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-1f6190cdc01233e878f3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLRLLRLLLR and one period](../../images/LLLLLLLLRLLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 432,279,727 | 432,279,728 | 432,280,234 | 516 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLRLLRLLLR.lean) proves continuation given the entrance at move 432,280,234. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLRLLRLLLR/highway`, `LLLLLLLLRLLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLRLLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLRLLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLRLLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLRLLRLLLR 516 -2 2 432280234
```
<!-- /claim-evidence -->
