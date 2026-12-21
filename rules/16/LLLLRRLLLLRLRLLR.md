# LLLLRRLLLLRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLLLLRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/bb9f03663f66fe1cce61.html#t-04dcf4e80acf1fe8d388) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLLLLRLRLLR and one period](../../images/LLLLRRLLLLRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,071,129,565 | 6,071,129,566 | 6,071,129,566 | 1,856 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRLLLLRLRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLLLLRLRLLR.lean) proves continuation given the entrance at move 6,071,129,566. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLLLRLRLLR/highway`, `LLLLRRLLLLRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLLLRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLLLRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLLLRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLLLRLRLLR 1856 -6 6 6071129566
```
<!-- /claim-evidence -->
