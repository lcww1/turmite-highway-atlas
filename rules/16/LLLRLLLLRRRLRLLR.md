# LLLRLLLLRRRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRRRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/40107388d55dd3fa0dd3.html#t-b3dc5d42bdfefd7ec4a7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLRRRLRLLR and one period](../../images/LLLRLLLLRRRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,555,516,817 | 1,555,516,818 | 1,555,516,818 | 256 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLLLRRRLRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLRRRLRLLR.lean) proves continuation given the entrance at move 1,555,516,818. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRRRLRLLR/highway`, `LLLRLLLLRRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRRRLRLLR 256 -2 -2 1555516818
```
<!-- /claim-evidence -->
