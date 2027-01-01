# LLRRLRLLRLLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRLLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-0d37252b440fe294ad79) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLRLLLLLRL and one period](../../images/LLRRLRLLRLLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 12,954,416,230 | 12,954,416,231 | 12,954,416,231 | 340 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLLRLLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLRLLLLLRL.lean) proves continuation given the entrance at move 12,954,416,231. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRLLLLLRL/highway`, `LLRRLRLLRLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRLLLLLRL 340 -2 -2 12954416231
```
<!-- /claim-evidence -->
