# LRLLRRLRLRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b8e71f6ccc73711fb538.html#t-36fbaa5e6a29cede58ec) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRLRLRLLRR and one period](../../images/LRLLRRLRLRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,940,080,007 | 3,940,080,008 | 3,940,080,026 | 552 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRLRLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRLRLRLLRR.lean) proves continuation given the entrance at move 3,940,080,026. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLRLRLLRR/highway`, `LRLLRRLRLRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLRLRLLRR 552 -4 -4 3940080026
```
<!-- /claim-evidence -->
