# LLLRRRRRLLLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRRRLLLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-282022841f8ddab276dc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRRRLLLRLRRR and one period](../../images/LLLRRRRRLLLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 34,232,640,734 | 34,232,640,735 | 34,232,640,932 | 198 | (-1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRRRLLLRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRRRLLLRLRRR.lean) proves continuation given the entrance at move 34,232,640,932. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRRRLLLRLRRR/highway`, `LLLRRRRRLLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRRRLLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRRRLLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRRRLLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRRRLLLRLRRR 198 -1 1 34232640932
```
<!-- /claim-evidence -->
