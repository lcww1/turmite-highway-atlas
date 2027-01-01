# LLLRLLRLLRLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cbd39bb38ce35e3e7c9f.html#t-2b6b1e501f71c9e048ee) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLRLRRRLR and one period](../../images/LLLRLLRLLRLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 62,772,220,880 | 62,772,220,881 | 62,772,221,026 | 292 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLLRLRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLRLRRRLR.lean) proves continuation given the entrance at move 62,772,221,026. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLRRRLR/highway`, `LLLRLLRLLRLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLRRRLR 292 2 -2 62772221026
```
<!-- /claim-evidence -->
