# LRLLRRLRRRRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e04f2cc3d259d85b552b.html#t-57109e18dee339197826) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRRRRRLLRL and one period](../../images/LRLLRRLRRRRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,859,577,970 | 1,859,577,971 | 1,859,578,239 | 860 | (-6, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRRRRRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRRRRRLLRL.lean) proves continuation given the entrance at move 1,859,578,239. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRRLLRL/highway`, `LRLLRRLRRRRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRRLLRL 860 -6 -2 1859578239
```
<!-- /claim-evidence -->
