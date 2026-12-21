# LRLLRLLRRLLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLRRLLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cbd39bb38ce35e3e7c9f.html#t-4dff6571eb1a933e656d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLRRLLLLLLR and one period](../../images/LRLLRLLRRLLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,597,043,901 | 4,597,043,902 | 4,597,043,902 | 220 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLLRRLLLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLRRLLLLLLR.lean) proves continuation given the entrance at move 4,597,043,902. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLRRLLLLLLR/highway`, `LRLLRLLRRLLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLRRLLLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRLLRRLLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLRRLLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLRRLLLLLLR 220 -2 -2 4597043902
```
<!-- /claim-evidence -->
