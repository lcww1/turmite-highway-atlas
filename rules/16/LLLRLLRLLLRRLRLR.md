# LLLRLLRLLLRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/160163c089b98aa689ac.html#t-fb598c9fb6b6eb02d67f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLLRRLRLR and one period](../../images/LLLRLLRLLLRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,932,871,866 | 2,932,871,867 | 2,932,871,970 | 304 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLLLRRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLLRRLRLR.lean) proves continuation given the entrance at move 2,932,871,970. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLRRLRLR/highway`, `LLLRLLRLLLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLRRLRLR 304 -2 2 2932871970
```
<!-- /claim-evidence -->
