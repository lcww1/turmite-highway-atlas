# LLLRLLRRLRLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3d531b6866fc58e6287f.html#t-25f00b091c77d1dcf884) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRLLRLLR and one period](../../images/LLLRLLRRLRLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 861,799,565 | 861,799,566 | 861,799,566 | 320 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRLLRLLR.lean) proves continuation given the entrance at move 861,799,566. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLRLLR/highway`, `LLLRLLRRLRLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLRLLR 320 -2 2 861799566
```
<!-- /claim-evidence -->
