# LLLLLRLLLLRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLLRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-abe6cd1edb58c3f6fab2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLLLRLRRLL and one period](../../images/LLLLLRLLLLRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 441,375,134 | 441,375,135 | 441,375,481 | 524 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLLLRLRRLL.lean) proves continuation given the entrance at move 441,375,481. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLLRLRRLL/highway`, `LLLLLRLLLLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLLRLRRLL 524 2 -2 441375481
```
<!-- /claim-evidence -->
