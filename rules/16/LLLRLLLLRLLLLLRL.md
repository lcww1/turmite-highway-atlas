# LLLRLLLLRLLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRLLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/40107388d55dd3fa0dd3.html#t-07d62295f8f178c5de09) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLRLLLLLRL and one period](../../images/LLLRLLLLRLLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 340,307,656 | 340,307,657 | 340,307,672 | 648 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLRLLLLLRL.lean) proves continuation given the entrance at move 340,307,672. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRLLLLLRL/highway`, `LLLRLLLLRLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRLLLLLRL 648 -4 4 340307672
```
<!-- /claim-evidence -->
