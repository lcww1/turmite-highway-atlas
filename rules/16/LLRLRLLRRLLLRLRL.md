# LLRLRLLRRLLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0bc51169bb65e9c93466.html#t-504dbfae481fddc152f9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRLLLRLRL and one period](../../images/LLRLRLLRRLLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 601,205,677 | 601,205,678 | 601,205,678 | 376 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRLLLRLRL.lean) proves continuation given the entrance at move 601,205,678. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLRLRL/highway`, `LLRLRLLRRLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLRLRL 376 2 -2 601205678
```
<!-- /claim-evidence -->
