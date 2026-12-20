# LRLLRLLLLLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLLLLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-cc7f39b3f4c47e7df659) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLLLLRLLLRR and one period](../../images/LRLLRLLLLLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 658,494,929 | 658,494,930 | 658,494,931 | 252 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLLLLRLLLRR.lean) proves continuation given the entrance at move 658,494,931. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLLLLRLLLRR/highway`, `LRLLRLLLLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLLLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLLRLLLLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLLLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLLLLRLLLRR 252 2 -2 658494931
```
<!-- /claim-evidence -->
