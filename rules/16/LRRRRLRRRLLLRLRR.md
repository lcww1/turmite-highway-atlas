# LRRRRLRRRLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0191c603a84b091da885.html#t-357190f6efb04de6f9b3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRRLRRRLLLRLRR and one period](../../images/LRRRRLRRRLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 618,533,498 | 618,533,499 | 618,533,499 | 368 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRRLRRRLLLRLRR.lean) proves continuation given the entrance at move 618,533,499. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLLRLRR/highway`, `LRRRRLRRRLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLLRLRR 368 2 2 618533499
```
<!-- /claim-evidence -->
