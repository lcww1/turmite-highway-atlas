# LRLLRRLRLLRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLLRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c1bedf9c8742b7c49d57.html#t-3af46525415e65aea64e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRLLRRLRRL and one period](../../images/LRLLRRLRLLRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 88,800,927,952 | 88,800,927,953 | 88,800,928,135 | 280 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRLLRRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRLLRRLRRL.lean) proves continuation given the entrance at move 88,800,928,135. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLLRRLRRL/highway`, `LRLLRRLRLLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLLRRLRRL 280 2 -2 88800928135
```
<!-- /claim-evidence -->
