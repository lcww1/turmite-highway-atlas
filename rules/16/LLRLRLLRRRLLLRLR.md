# LLRLRLLRRRLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRRLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8acf1d4423485ed4517c.html#t-796fb4e159c86d76efb1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRRLLLRLR and one period](../../images/LLRLRLLRRRLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 400,281,472 | 400,281,473 | 400,281,476 | 1,352 | (-8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRRLLLRLR.lean) proves continuation given the entrance at move 400,281,476. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRRLLLRLR/highway`, `LLRLRLLRRRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRRLLLRLR 1352 -8 -8 400281476
```
<!-- /claim-evidence -->
