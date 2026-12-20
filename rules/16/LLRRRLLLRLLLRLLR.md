# LLRRRLLLRLLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRLLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/22ee4fc7782500ca773c.html#t-ec1089cb53cde2cb401c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLRLLLRLLR and one period](../../images/LLRRRLLLRLLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 241,332,188 | 241,332,189 | 241,332,189 | 196 | (+0, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLRLLLRLLR.lean) proves continuation given the entrance at move 241,332,189. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRLLLRLLR/highway`, `LLRRRLLLRLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRLLLRLLR 196 0 2 241332189
```
<!-- /claim-evidence -->
