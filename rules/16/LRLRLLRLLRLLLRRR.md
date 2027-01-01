# LRLRLLRLLRLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLRLLRLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/adde39270902c70ad7ff.html#t-2d617ccea7b190f22c66) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLRLLRLLLRRR and one period](../../images/LRLRLLRLLRLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 14,314,383,857 | 14,314,383,858 | 14,314,384,125 | 272 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLRLLRLLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLRLLRLLLRRR.lean) proves continuation given the entrance at move 14,314,384,125. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLRLLRLLLRRR/highway`, `LRLRLLRLLRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLRLLRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLRLLRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLRLLRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLRLLRLLLRRR 272 -2 -2 14314384125
```
<!-- /claim-evidence -->
