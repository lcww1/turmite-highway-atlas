# LLLLLLLLLRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLLRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c8c0c33c91d017a790f7.html#t-749e50cc899760febc2d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLLRLLLLRR and one period](../../images/LLLLLLLLLRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,825,639,279 | 2,825,639,280 | 2,825,639,293 | 1,296 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLLRLLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLLRLLLLRR.lean) proves continuation given the entrance at move 2,825,639,293. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLRLLLLRR/highway`, `LLLLLLLLLRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLRLLLLRR 1296 2 2 2825639293
```
<!-- /claim-evidence -->
