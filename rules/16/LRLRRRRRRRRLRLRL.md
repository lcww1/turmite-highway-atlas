# LRLRRRRRRRRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRRRRRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c443f9b65a47c307ea01.html#t-66165176da53f0b11bd7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRRRRRRLRLRL and one period](../../images/LRLRRRRRRRRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 232,610,374 | 232,610,375 | 232,610,441 | 472 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRRRRRRLRLRL.lean) proves continuation given the entrance at move 232,610,441. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRRRRRLRLRL/highway`, `LRLRRRRRRRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRRRRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRRRRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRRRRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRRRRRLRLRL 472 2 -2 232610441
```
<!-- /claim-evidence -->
