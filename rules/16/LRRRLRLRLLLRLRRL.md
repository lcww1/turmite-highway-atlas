# LRRRLRLRLLLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRLRLLLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f2db41e4263ab0857837.html#t-effca0ba2d6ca8cc35df) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRLRLLLRLRRL and one period](../../images/LRRRLRLRLLLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 18,812,863,951 | 18,812,863,952 | 18,812,864,087 | 652 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRLRLLLRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRLRLLLRLRRL.lean) proves continuation given the entrance at move 18,812,864,087. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRLRLLLRLRRL/highway`, `LRRRLRLRLLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRLRLLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRRRLRLRLLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRLRLLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRLRLLLRLRRL 652 -4 -4 18812864087
```
<!-- /claim-evidence -->
