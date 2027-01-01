# LLRRLRLRLRRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLRRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-73b863ceab80d8400c5f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLRRLLLRR and one period](../../images/LLRRLRLRLRRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 13,430,499,954 | 13,430,499,955 | 13,430,500,224 | 288 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLRLRRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLRRLLLRR.lean) proves continuation given the entrance at move 13,430,500,224. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLRRLLLRR/highway`, `LLRRLRLRLRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLRRLLLRR 288 -2 2 13430500224
```
<!-- /claim-evidence -->
