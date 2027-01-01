# LRLLLRLRLLRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRLLRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6291a1f34db8b10f1c53.html#t-10afab79a6ef630dd92f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRLRLLRLLRLR and one period](../../images/LRLLLRLRLLRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 23,164,952,212 | 23,164,952,213 | 23,164,952,213 | 244 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRLRLLRLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRLRLLRLLRLR.lean) proves continuation given the entrance at move 23,164,952,213. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRLLRLLRLR/highway`, `LRLLLRLRLLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRLLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRLLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRLLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRLLRLLRLR 244 -2 2 23164952213
```
<!-- /claim-evidence -->
