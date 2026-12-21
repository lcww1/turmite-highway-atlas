# LLLRLRRLRLRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b8c007fd3b021555cdbc.html#t-717bc287f791c8d70c1d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLRLRLLLLR and one period](../../images/LLLRLRRLRLRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,663,964,874 | 2,663,964,875 | 2,663,965,627 | 776 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRLRLRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLRLRLLLLR.lean) proves continuation given the entrance at move 2,663,965,627. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLRLLLLR/highway`, `LLLRLRRLRLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLRLLLLR 776 -4 -4 2663965627
```
<!-- /claim-evidence -->
