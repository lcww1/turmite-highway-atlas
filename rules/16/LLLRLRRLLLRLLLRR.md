# LLLRLRRLLLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ab7e45b800b65f5f4ffa.html#t-d98c66e9f71a10e76951) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLLLRLLLRR and one period](../../images/LLLRLRRLLLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,645,003,285 | 2,645,003,286 | 2,645,003,286 | 300 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRLLLRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLLLRLLLRR.lean) proves continuation given the entrance at move 2,645,003,286. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLLRLLLRR/highway`, `LLLRLRRLLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLLRLLLRR 300 2 2 2645003286
```
<!-- /claim-evidence -->
