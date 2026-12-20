# LLLRLLRLLLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6320b83f125f50946457.html#t-659d85e589cf6fc200fa) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLLRLLLLL and one period](../../images/LLLRLLRLLLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 498,021,448 | 498,021,449 | 498,021,449 | 424 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLLRLLLLL.lean) proves continuation given the entrance at move 498,021,449. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLRLLLLL/highway`, `LLLRLLRLLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLRLLLLL 424 -2 -2 498021449
```
<!-- /claim-evidence -->
