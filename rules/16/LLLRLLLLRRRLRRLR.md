# LLLRLLLLRRRLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRRRLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eaffd91fe1c895ed96f8.html#t-930aaf0e0da14ea6d4df) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLRRRLRRLR and one period](../../images/LLLRLLLLRRRLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,276,395,819 | 3,276,395,820 | 3,276,395,821 | 304 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLLLRRRLRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLRRRLRRLR.lean) proves continuation given the entrance at move 3,276,395,821. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRRRLRRLR/highway`, `LLLRLLLLRRRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRRRLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRRRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRRRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRRRLRRLR 304 -2 -2 3276395821
```
<!-- /claim-evidence -->
