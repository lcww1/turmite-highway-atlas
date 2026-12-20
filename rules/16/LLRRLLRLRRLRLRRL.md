# LLRRLLRLRRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRLRRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-e79d13ba65a8b744f9b9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRLRRLRLRRL and one period](../../images/LLRRLLRLRRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 701,465,795 | 701,465,796 | 701,465,852 | 118 | (+1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRLRRLRLRRL.lean) proves continuation given the entrance at move 701,465,852. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRLRRLRLRRL/highway`, `LLRRLLRLRRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRLRRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRLRRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRLRRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRLRRLRLRRL 118 1 -1 701465852
```
<!-- /claim-evidence -->
