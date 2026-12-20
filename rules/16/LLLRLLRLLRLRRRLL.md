# LLLRLLRLLRLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ae32ba3611f10dfc3a5.html#t-f77e2d5b0cb704fe45df) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLRLRRRLL and one period](../../images/LLLRLLRLLRLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 775,181,273 | 775,181,274 | 775,181,348 | 560 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLRLRRRLL.lean) proves continuation given the entrance at move 775,181,348. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLRRRLL/highway`, `LLLRLLRLLRLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLRRRLL 560 4 -4 775181348
```
<!-- /claim-evidence -->
