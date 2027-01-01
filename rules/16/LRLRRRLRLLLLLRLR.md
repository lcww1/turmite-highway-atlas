# LRLRRRLRLLLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLLLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/99d7e690ade6ddd64324.html#t-0fd7dd5c93de6b5560c9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRLLLLLRLR and one period](../../images/LRLRRRLRLLLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 55,652,383,883 | 55,652,383,884 | 55,652,383,908 | 272 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRLLLLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRLLLLLRLR.lean) proves continuation given the entrance at move 55,652,383,908. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLLLLLRLR/highway`, `LRLRRRLRLLLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLLLLLRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLLLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLLLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLLLLLRLR 272 2 2 55652383908
```
<!-- /claim-evidence -->
