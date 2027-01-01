# LRRLRLLRRRLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRRLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ea8d9adb97642131f96c.html#t-50122d0544bfe6bccf43) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRRLLRRRR and one period](../../images/LRRLRLLRRRLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 15,235,651,407 | 15,235,651,408 | 15,235,651,634 | 240 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLLRRRLLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRRLLRRRR.lean) proves continuation given the entrance at move 15,235,651,634. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRRLLRRRR/highway`, `LRRLRLLRRRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRRLLRRRR 240 2 2 15235651634
```
<!-- /claim-evidence -->
