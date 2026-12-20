# LRLLRLLLLRLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLLLRLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/924c3d1097a11e784846.html#t-8a23371535031dd8f0b6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLLLRLLLRLR and one period](../../images/LRLLRLLLLRLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 108,945,884 | 108,945,885 | 108,945,890 | 1,852 | (+2, +10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLLLRLLLRLR.lean) proves continuation given the entrance at move 108,945,890. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLLLRLLLRLR/highway`, `LRLLRLLLLRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLLLRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LRLLRLLLLRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLLLRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLLLRLLLRLR 1852 2 10 108945890
```
<!-- /claim-evidence -->
