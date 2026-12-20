# LRLRLLLLRLRRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLLRLRRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d08833ea20ec9a394d7e.html#t-aa23f96ceff5fe5335d1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLLRLRRRRLR and one period](../../images/LRLRLLLLRLRRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 109,430,517 | 109,430,518 | 109,430,714 | 244 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLLRLRRRRLR.lean) proves continuation given the entrance at move 109,430,714. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLLRLRRRRLR/highway`, `LRLRLLLLRLRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLLRLRRRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLLRLRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLLRLRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLLRLRRRRLR 244 -2 -2 109430714
```
<!-- /claim-evidence -->
