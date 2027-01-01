# LLRRRLLRLLLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6320b83f125f50946457.html#t-27b2d848894292044109) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLLLRRLRR and one period](../../images/LLRRRLLRLLLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 12,842,006,199 | 12,842,006,200 | 12,842,006,224 | 276 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLRLLLRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLLLRRLRR.lean) proves continuation given the entrance at move 12,842,006,224. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLRRLRR/highway`, `LLRRRLLRLLLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLRRLRR 276 -2 2 12842006224
```
<!-- /claim-evidence -->
