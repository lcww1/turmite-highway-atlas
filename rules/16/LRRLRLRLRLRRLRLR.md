# LRRLRLRLRLRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRLRLRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f164ac7e302652f38528.html#t-04a9629244d31e543d35) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRLRLRRLRLR and one period](../../images/LRRLRLRLRLRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,447,657,924 | 6,447,657,925 | 6,447,657,925 | 212 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRLRLRRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRLRLRRLRLR.lean) proves continuation given the entrance at move 6,447,657,925. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRLRLRRLRLR/highway`, `LRRLRLRLRLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRLRLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRLRLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRLRLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRLRLRRLRLR 212 -2 2 6447657925
```
<!-- /claim-evidence -->
