# LRLLRRLRRRRRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/82fe3b7963e03c0e078e.html#t-8f3f20f07a080d5ecf30) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRRRRRRRRR and one period](../../images/LRLLRRLRRRRRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 247,801,442 | 247,801,443 | 247,801,444 | 732 | (-2, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRRRRRRRRR.lean) proves continuation given the entrance at move 247,801,444. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRRRRRR/highway`, `LRLLRRLRRRRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRRRRRR 732 -2 6 247801444
```
<!-- /claim-evidence -->
