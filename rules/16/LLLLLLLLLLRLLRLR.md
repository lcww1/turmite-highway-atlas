# LLLLLLLLLLRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLLLRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/40107388d55dd3fa0dd3.html#t-4c65a7f2273a7e6333ff) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLLLRLLRLR and one period](../../images/LLLLLLLLLLRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 13,635,404,116 | 13,635,404,117 | 13,635,404,122 | 632 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLLLLRLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLLLRLLRLR.lean) proves continuation given the entrance at move 13,635,404,122. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLLRLLRLR/highway`, `LLLLLLLLLLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLLRLLRLR 632 2 -2 13635404122
```
<!-- /claim-evidence -->
