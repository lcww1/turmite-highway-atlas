# LLRRRLRRLRLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLRLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-f775f72c37c127aff165) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRLRLRRLRL and one period](../../images/LLRRRLRRLRLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 416,492,529 | 416,492,530 | 416,492,530 | 244 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLRLRRLRL.lean) proves continuation given the entrance at move 416,492,530. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLRLRRLRL/highway`, `LLRRRLRRLRLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLRLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLRLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLRLRRLRL 244 -2 -2 416492530
```
<!-- /claim-evidence -->
