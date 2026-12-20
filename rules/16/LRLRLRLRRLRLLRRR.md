# LRLRLRLRRLRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2384711591cbaffc10c2.html#t-ea2d2025baae9d865bb7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRLRLLRRR and one period](../../images/LRLRLRLRRLRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 776,211,483 | 776,211,484 | 776,211,484 | 1,132 | (-8, +12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRLRLLRRR.lean) proves continuation given the entrance at move 776,211,484. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRLLRRR/highway`, `LRLRLRLRRLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRLLRRR 1132 -8 12 776211484
```
<!-- /claim-evidence -->
