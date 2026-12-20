# LRLLRRLRRRRRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/82fe3b7963e03c0e078e.html#t-8f3f20f07a080d5ecf30) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRRRRRRLLR and one period](../../images/LRLLRRLRRRRRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 386,311,538 | 386,311,539 | 386,311,540 | 732 | (-2, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRRRRRRLLR.lean) proves continuation given the entrance at move 386,311,540. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRRRLLR/highway`, `LRLLRRLRRRRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRRRLLR 732 -2 6 386311540
```
<!-- /claim-evidence -->
