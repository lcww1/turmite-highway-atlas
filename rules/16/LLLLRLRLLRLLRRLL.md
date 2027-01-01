# LLLLRLRLLRLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLLRLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-0170b5cc94df3f1761f6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRLLRLLRRLL and one period](../../images/LLLLRLRLLRLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 84,787,833,997 | 84,787,833,998 | 84,787,834,384 | 400 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRLLRLLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRLLRLLRRLL.lean) proves continuation given the entrance at move 84,787,834,384. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLLRLLRRLL/highway`, `LLLLRLRLLRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLLRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLLRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLLRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLLRLLRRLL 400 2 2 84787834384
```
<!-- /claim-evidence -->
