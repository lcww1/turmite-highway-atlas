# LLRRLLRLLLRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRLLLRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-6a28bd625dd55e0a63cd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRLLLRRLRRL and one period](../../images/LLRRLLRLLLRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 211,356,379 | 211,356,380 | 211,356,380 | 184 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRLLLRRLRRL.lean) proves continuation given the entrance at move 211,356,380. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRLLLRRLRRL/highway`, `LLRRLLRLLLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRLLLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRLLLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRLLLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRLLLRRLRRL 184 2 2 211356380
```
<!-- /claim-evidence -->
