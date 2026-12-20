# LRRLRLLRRLLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRLLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/461c317cf1fb956acc54.html#t-8bf34f45f1de61970a32) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRLLRLRRL and one period](../../images/LRRLRLLRRLLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 198,578,567 | 198,578,568 | 198,578,572 | 208 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRLLRLRRL.lean) proves continuation given the entrance at move 198,578,572. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRLLRLRRL/highway`, `LRRLRLLRRLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRLLRLRRL 208 -2 -2 198578572
```
<!-- /claim-evidence -->
