# LRLRRRLRLLRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLLRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0975ab8efe31505b3986.html#t-6fae6c422c7198da3166) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRLLRRRLRR and one period](../../images/LRLRRRLRLLRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 19,570,907,347 | 19,570,907,348 | 19,570,907,544 | 220 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRLLRRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRLLRRRLRR.lean) proves continuation given the entrance at move 19,570,907,544. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLLRRRLRR/highway`, `LRLRRRLRLLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLLRRRLRR 220 2 2 19570907544
```
<!-- /claim-evidence -->
