# LLRRLRLLRRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-32907e2a485eecb5e4ed) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLRRLRLRRL and one period](../../images/LLRRLRLLRRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 684,984,044 | 684,984,045 | 684,984,045 | 180 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLRRLRLRRL.lean) proves continuation given the entrance at move 684,984,045. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRRLRLRRL/highway`, `LLRRLRLLRRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRRLRLRRL 180 -2 2 684984045
```
<!-- /claim-evidence -->
