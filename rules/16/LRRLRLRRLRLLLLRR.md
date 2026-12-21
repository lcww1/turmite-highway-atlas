# LRRLRLRRLRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4a047003eeeb88678484.html#t-064cd8d1cf1557c4db51) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRRLRLLLLRR and one period](../../images/LRRLRLRRLRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,231,243,054 | 1,231,243,055 | 1,231,243,055 | 432 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRRLRLLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRRLRLLLLRR.lean) proves continuation given the entrance at move 1,231,243,055. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLRLLLLRR/highway`, `LRRLRLRRLRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLRLLLLRR 432 -2 -2 1231243055
```
<!-- /claim-evidence -->
