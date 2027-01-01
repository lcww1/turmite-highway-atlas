# LLLRLRRLRLLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/40107388d55dd3fa0dd3.html#t-5e876328ab543a2cb556) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLRLLLRLLR and one period](../../images/LLLRLRRLRLLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 21,113,696,293 | 21,113,696,294 | 21,113,696,295 | 248 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRLRLLLRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLRLLLRLLR.lean) proves continuation given the entrance at move 21,113,696,295. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLLLRLLR/highway`, `LLLRLRRLRLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLLLRLLR 248 -2 -2 21113696295
```
<!-- /claim-evidence -->
