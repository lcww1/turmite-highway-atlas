# LLLRRLRLLRLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLRLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3f5a5219d86d703e2752.html#t-fd6500deade511d80261) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRLLRLRRLRL and one period](../../images/LLLRRLRLLRLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 511,116,377 | 511,116,378 | 511,116,379 | 78 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLLRLRRLRL.lean) proves continuation given the entrance at move 511,116,379. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLRLRRLRL/highway`, `LLLRRLRLLRLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLRLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLRLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLRLRRLRL 78 -1 -1 511116379
```
<!-- /claim-evidence -->
