# LRLLRRLRRRRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/82fe3b7963e03c0e078e.html#t-8f3f20f07a080d5ecf30) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRRRRRRLRR and one period](../../images/LRLLRRLRRRRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 171,418,838 | 171,418,839 | 171,418,839 | 732 | (+2, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRRRRRRLRR.lean) proves continuation given the entrance at move 171,418,839. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRRRLRR/highway`, `LRLLRRLRRRRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRRRLRR 732 2 -6 171418839
```
<!-- /claim-evidence -->
