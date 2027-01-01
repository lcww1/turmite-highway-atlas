# LLRRRLRLLLRLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLRLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5306498c6034b6c5284e.html#t-a6495f8052cc75d77e6c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRLLLRLRLRR and one period](../../images/LLRRRLRLLLRLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 24,520,651,438 | 24,520,651,439 | 24,520,651,458 | 4,704 | (-10, -10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRLLLRLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRLLLRLRLRR.lean) proves continuation given the entrance at move 24,520,651,458. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLRLRLRR/highway`, `LLRRRLRLLLRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLRLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLRLRLRR 4704 -10 -10 24520651458
```
<!-- /claim-evidence -->
