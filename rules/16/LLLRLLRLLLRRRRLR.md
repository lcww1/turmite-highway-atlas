# LLLRLLRLLLRRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLRRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/73c093cd0e451e6989c9.html#t-67fd18c959fc54185f74) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLLRRRRLR and one period](../../images/LLLRLLRLLLRRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 12,305,702,952 | 12,305,702,953 | 12,305,703,181 | 452 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLLLRRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLLRRRRLR.lean) proves continuation given the entrance at move 12,305,703,181. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLRRRRLR/highway`, `LLLRLLRLLLRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLRRRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLRRRRLR 452 -2 -2 12305703181
```
<!-- /claim-evidence -->
