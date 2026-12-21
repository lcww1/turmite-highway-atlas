# LLRLRLLRRLLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2856ad5253c6efe18097.html#t-4c16f72ca6084f20088b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRLLRRLRR and one period](../../images/LLRLRLLRRLLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,085,564,457 | 5,085,564,458 | 5,085,564,458 | 376 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRRLLRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRLLRRLRR.lean) proves continuation given the entrance at move 5,085,564,458. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLRRLRR/highway`, `LLRLRLLRRLLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLRRLRR 376 -2 2 5085564458
```
<!-- /claim-evidence -->
