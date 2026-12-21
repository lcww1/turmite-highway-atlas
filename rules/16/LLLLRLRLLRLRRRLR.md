# LLLLRLRLLRLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLLRLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-3354d67c1b13eace5d5b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRLLRLRRRLR and one period](../../images/LLLLRLRLLRLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,533,311,349 | 6,533,311,350 | 6,533,311,350 | 134 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRLLRLRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRLLRLRRRLR.lean) proves continuation given the entrance at move 6,533,311,350. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLLRLRRRLR/highway`, `LLLLRLRLLRLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLLRLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLLRLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLLRLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLLRLRRRLR 134 1 1 6533311350
```
<!-- /claim-evidence -->
