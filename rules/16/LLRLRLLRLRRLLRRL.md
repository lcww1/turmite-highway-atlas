# LLRLRLLRLRRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/461c317cf1fb956acc54.html#t-44467bedc425b754e6b5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLRRLLRRL and one period](../../images/LLRLRLLRLRRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 766,032,141 | 766,032,142 | 766,032,142 | 188 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLRRLLRRL.lean) proves continuation given the entrance at move 766,032,142. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRRLLRRL/highway`, `LLRLRLLRLRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRRLLRRL 188 2 -2 766032142
```
<!-- /claim-evidence -->
