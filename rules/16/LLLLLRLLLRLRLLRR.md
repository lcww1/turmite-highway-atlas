# LLLLLRLLLRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d367be546f929417aee3.html#t-de1423dec5ff26fd5bfb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLLRLRLLRR and one period](../../images/LLLLLRLLLRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 60,970,826,635 | 60,970,826,636 | 60,970,826,639 | 464 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLLLRLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLLRLRLLRR.lean) proves continuation given the entrance at move 60,970,826,639. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLRLRLLRR/highway`, `LLLLLRLLLRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLRLRLLRR 464 -2 -2 60970826639
```
<!-- /claim-evidence -->
