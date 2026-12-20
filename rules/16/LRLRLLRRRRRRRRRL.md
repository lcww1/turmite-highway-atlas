# LRLRLLRRRRRRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLRRRRRRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ea8722f0ede9ff9664c5.html#t-9957301bca142574a0b7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLRRRRRRRRRL and one period](../../images/LRLRLLRRRRRRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 584,548,570 | 584,548,571 | 584,548,589 | 1,420 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLRRRRRRRRRL.lean) proves continuation given the entrance at move 584,548,589. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLRRRRRRRRRL/highway`, `LRLRLLRRRRRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLRRRRRRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLLRRRRRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLRRRRRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLRRRRRRRRRL 1420 -6 6 584548589
```
<!-- /claim-evidence -->
