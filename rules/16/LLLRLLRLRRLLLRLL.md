# LLLRLLRLRRLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c12dd44e4acb49895119.html#t-6f4e8a04f692bf127c97) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRRLLLRLL and one period](../../images/LLLRLLRLRRLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 457,159,847 | 457,159,848 | 457,160,210 | 380 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRRLLLRLL.lean) proves continuation given the entrance at move 457,160,210. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRLLLRLL/highway`, `LLLRLLRLRRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRLLLRLL 380 -2 -2 457160210
```
<!-- /claim-evidence -->
