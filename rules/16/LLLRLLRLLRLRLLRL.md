# LLLRLLRLLRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/df7276888aa0f8417046.html#t-add2749ac589b10ddfd1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLRLRLLRL and one period](../../images/LLLRLLRLLRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 49,636,042,978 | 49,636,042,979 | 49,636,042,979 | 280 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLLRLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLRLRLLRL.lean) proves continuation given the entrance at move 49,636,042,979. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLRLLRL/highway`, `LLLRLLRLLRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLRLLRL 280 -2 2 49636042979
```
<!-- /claim-evidence -->
