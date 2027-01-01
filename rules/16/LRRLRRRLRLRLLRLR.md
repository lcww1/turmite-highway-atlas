# LRRLRRRLRLRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRRLRLRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html#t-1e1acd2b2246e662a924) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRRRLRLRLLRLR and one period](../../images/LRRLRRRLRLRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 41,222,952,057 | 41,222,952,058 | 41,222,952,068 | 204 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRRLRLRLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRRRLRLRLLRLR.lean) proves continuation given the entrance at move 41,222,952,068. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRRLRLRLLRLR/highway`, `LRRLRRRLRLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRRLRLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LRRLRRRLRLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRRLRLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRRLRLRLLRLR 204 -2 2 41222952068
```
<!-- /claim-evidence -->
