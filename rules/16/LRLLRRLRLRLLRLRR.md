# LRLLRRLRLRLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLRLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/822ffc48c4b0c55e7fb9.html#t-288269ad5764f4b66477) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRLRLLRLRR and one period](../../images/LRLLRRLRLRLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 18,547,161,067 | 18,547,161,068 | 18,547,161,068 | 260 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRLRLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRLRLLRLRR.lean) proves continuation given the entrance at move 18,547,161,068. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLRLLRLRR/highway`, `LRLLRRLRLRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLRLLRLRR 260 2 -2 18547161068
```
<!-- /claim-evidence -->
