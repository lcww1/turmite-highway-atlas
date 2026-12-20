# LLRRLLRLLLLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRLLLLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html#t-7c1a6db564bec6a9b8e9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRLLLLLRLLR and one period](../../images/LLRRLLRLLLLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 144,267,371 | 144,267,372 | 144,267,524 | 156 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRLLLLLRLLR.lean) proves continuation given the entrance at move 144,267,524. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRLLLLLRLLR/highway`, `LLRRLLRLLLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRLLLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLLRLLLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRLLLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRLLLLLRLLR 156 -2 2 144267524
```
<!-- /claim-evidence -->
