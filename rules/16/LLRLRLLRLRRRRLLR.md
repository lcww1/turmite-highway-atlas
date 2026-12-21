# LLRLRLLRLRRRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRRRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ec9066d8d5dff1fd257.html#t-ec1d0206e63e71b842a5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLRRRRLLR and one period](../../images/LLRLRLLRLRRRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,682,543,032 | 6,682,543,033 | 6,682,543,034 | 236 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRLRRRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLRRRRLLR.lean) proves continuation given the entrance at move 6,682,543,034. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRRRRLLR/highway`, `LLRLRLLRLRRRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRRRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRRRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRRRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRRRRLLR 236 2 -2 6682543034
```
<!-- /claim-evidence -->
