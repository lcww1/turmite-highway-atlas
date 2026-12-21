# LLLLRLLLRLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c11e27360610fda174f1.html#t-7d4ff145af202074aa0f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRLLLRLRR and one period](../../images/LLLLRLLLRLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 8,409,525,535 | 8,409,525,536 | 8,409,525,746 | 356 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLLRLLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRLLLRLRR.lean) proves continuation given the entrance at move 8,409,525,746. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLLLRLRR/highway`, `LLLLRLLLRLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLLLRLRR 356 2 2 8409525746
```
<!-- /claim-evidence -->
