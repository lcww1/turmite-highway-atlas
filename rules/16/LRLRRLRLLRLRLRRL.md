# LRLRRLRLLRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLLRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/99d7e690ade6ddd64324.html#t-cc347fe3f06b17a86cdc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLLRLRLRRL and one period](../../images/LRLRRLRLLRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 240,652,168 | 240,652,169 | 240,652,169 | 192 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLLRLRLRRL.lean) proves continuation given the entrance at move 240,652,169. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLLRLRLRRL/highway`, `LRLRRLRLLRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLLRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLLRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLLRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLLRLRLRRL 192 -2 2 240652169
```
<!-- /claim-evidence -->
