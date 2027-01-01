# LLRRRLRLLLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4acd72a80340f98e53e4.html#t-893c9b6bed3da403cc46) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRLLLLLRLRR and one period](../../images/LLRRRLRLLLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 33,497,168,746 | 33,497,168,747 | 33,497,169,411 | 668 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRLLLLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRLLLLLRLRR.lean) proves continuation given the entrance at move 33,497,169,411. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLLLRLRR/highway`, `LLRRRLRLLLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLLLRLRR 668 -2 2 33497169411
```
<!-- /claim-evidence -->
