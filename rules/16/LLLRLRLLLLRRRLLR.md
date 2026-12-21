# LLLRLRLLLLRRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRLLLLRRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fa8e8361f250cd8211bf.html#t-134d47ae463d4127ce0a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRLLLLRRRLLR and one period](../../images/LLLRLRLLLLRRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,103,890,318 | 1,103,890,319 | 1,103,890,322 | 712 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRLLLLRRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRLLLLRRRLLR.lean) proves continuation given the entrance at move 1,103,890,322. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRLLLLRRRLLR/highway`, `LLLRLRLLLLRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRLLLLRRRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRLLLLRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRLLLLRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRLLLLRRRLLR 712 -4 4 1103890322
```
<!-- /claim-evidence -->
