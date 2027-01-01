# LLLLRLLRLRLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRLRLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c11cd5e0e0dcadf61942.html#t-71e7cca6ae8e20d7880b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRLRLLLLLR and one period](../../images/LLLLRLLRLRLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 90,341,965,545 | 90,341,965,546 | 90,341,965,546 | 356 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLRLRLLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRLRLLLLLR.lean) proves continuation given the entrance at move 90,341,965,546. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRLRLLLLLR/highway`, `LLLLRLLRLRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRLRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRLRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRLRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRLRLLLLLR 356 -2 -2 90341965546
```
<!-- /claim-evidence -->
