# LLLRLRRLRRRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRRRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9adeca99dbc92b95488b.html#t-0f7b6f621c7d7d473bb5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLRRRRLLRL and one period](../../images/LLLRLRRLRRRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 163,626,256 | 163,626,257 | 163,626,427 | 184 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLRRRRLLRL.lean) proves continuation given the entrance at move 163,626,427. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRRRRLLRL/highway`, `LLLRLRRLRRRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRRRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRRRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRRRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRRRRLLRL 184 -2 2 163626427
```
<!-- /claim-evidence -->
