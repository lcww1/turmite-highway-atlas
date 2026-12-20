# LLLRLRRLLLRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLLRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c374fc02d002684c55c1.html#t-9867e5f0747011bbffc0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLLLRLRLLR and one period](../../images/LLLRLRRLLLRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 218,052,085 | 218,052,086 | 218,052,086 | 228 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLLLRLRLLR.lean) proves continuation given the entrance at move 218,052,086. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLLRLRLLR/highway`, `LLLRLRRLLLRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLLRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLLRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLLRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLLRLRLLR 228 -2 2 218052086
```
<!-- /claim-evidence -->
