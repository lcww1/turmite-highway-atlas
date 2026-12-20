# LLLRLLRRLRLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/46369a2eee218fbf8ea8.html#t-8e72c99040bff1dd181d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRLLRLRL and one period](../../images/LLLRLLRRLRLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 208,143,088 | 208,143,089 | 208,143,089 | 800 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRLLRLRL.lean) proves continuation given the entrance at move 208,143,089. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLRLRL/highway`, `LLLRLLRRLRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLRLRL 800 -2 -2 208143089
```
<!-- /claim-evidence -->
