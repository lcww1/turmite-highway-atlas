# LLRLRLRRRLLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRRLLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/847979293967668982ca.html#t-3c429e5ec9e223eea86d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRRLLRLLRL and one period](../../images/LLRLRLRRRLLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 153,703,898 | 153,703,899 | 153,703,899 | 1,454 | (+9, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRRLLRLLRL.lean) proves continuation given the entrance at move 153,703,899. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRRLLRLLRL/highway`, `LLRLRLRRRLLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRRLLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRRLLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRRLLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRRLLRLLRL 1454 9 3 153703899
```
<!-- /claim-evidence -->
