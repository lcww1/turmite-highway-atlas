# LLLLLRRLRLLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLRLLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-2fc198c941c8c3a12022) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRLRLLRLLRL and one period](../../images/LLLLLRRLRLLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 12,481,849,810 | 12,481,849,811 | 12,481,849,832 | 248 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRRLRLLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRLRLLRLLRL.lean) proves continuation given the entrance at move 12,481,849,832. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLRLLRLLRL/highway`, `LLLLLRRLRLLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLRLLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLRLLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLRLLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLRLLRLLRL 248 -2 2 12481849832
```
<!-- /claim-evidence -->
