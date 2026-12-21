# LLRRLRLRLLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-ad151439dbc9e28fd07c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLLRLLLRR and one period](../../images/LLRRLRLRLLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,711,696,307 | 6,711,696,308 | 6,711,696,308 | 276 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLRLLRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLLRLLLRR.lean) proves continuation given the entrance at move 6,711,696,308. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLRLLLRR/highway`, `LLRRLRLRLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLRLLLRR 276 2 -2 6711696308
```
<!-- /claim-evidence -->
