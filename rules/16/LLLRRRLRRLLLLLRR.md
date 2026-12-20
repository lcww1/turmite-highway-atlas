# LLLRRRLRRLLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRLLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-07f4a94a8cc5db40fe74) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRRLLLLLRR and one period](../../images/LLLRRRLRRLLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 712,059,399 | 712,059,400 | 712,059,404 | 388 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRRLLLLLRR.lean) proves continuation given the entrance at move 712,059,404. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRLLLLLRR/highway`, `LLLRRRLRRLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRLLLLLRR 388 -2 2 712059404
```
<!-- /claim-evidence -->
