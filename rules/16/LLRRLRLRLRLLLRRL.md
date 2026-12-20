# LLRRLRLRLRLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLRLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-767e3f0f63a7c96a50f9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLRLLLRRL and one period](../../images/LLRRLRLRLRLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 176,474,121 | 176,474,122 | 176,474,126 | 180 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLRLLLRRL.lean) proves continuation given the entrance at move 176,474,126. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLRLLLRRL/highway`, `LLRRLRLRLRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLRLLLRRL 180 -2 -2 176474126
```
<!-- /claim-evidence -->
