# LLRRRLLLRLLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRLLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3400e5e5a655c525ca43.html#t-691928be059bdeeef343) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLRLLRLRRL and one period](../../images/LLRRRLLLRLLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 232,961,821 | 232,961,822 | 232,961,822 | 1,020 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLRLLRLRRL.lean) proves continuation given the entrance at move 232,961,822. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRLLRLRRL/highway`, `LLRRRLLLRLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRLLRLRRL 1020 6 -6 232961822
```
<!-- /claim-evidence -->
