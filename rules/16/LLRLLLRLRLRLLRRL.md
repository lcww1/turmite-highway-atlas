# LLRLLLRLRLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLRLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8bf1094568efdf151518.html#t-7b08af6c6477ee2c2fdb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRLRLRLLRRL and one period](../../images/LLRLLLRLRLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 130,433,866 | 130,433,867 | 130,433,989 | 296 | (+4, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRLRLRLLRRL.lean) proves continuation given the entrance at move 130,433,989. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLRLRLLRRL/highway`, `LLRLLLRLRLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLRLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLRLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLRLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLRLRLLRRL 296 4 0 130433989
```
<!-- /claim-evidence -->
