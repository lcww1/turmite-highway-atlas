# LRRRRLRRRLLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRLRRRLLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f0a4a8e74d93833d15a3.html#t-3b6e949288f9edbbc914) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRRLRRRLLRLRLR and one period](../../images/LRRRRLRRRLLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 10,412,784,522 | 10,412,784,523 | 10,412,784,523 | 368 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRLRRRLLRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRRLRRRLLRLRLR.lean) proves continuation given the entrance at move 10,412,784,523. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRLRRRLLRLRLR/highway`, `LRRRRLRRRLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRLRRRLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LRRRRLRRRLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRLRRRLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRLRRRLLRLRLR 368 -2 -2 10412784523
```
<!-- /claim-evidence -->
