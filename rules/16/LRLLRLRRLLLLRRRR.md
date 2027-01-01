# LRLLRLRRLLLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLLLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6caa5b728401006d9a00.html#t-ebc86d08eea62ab3d9a0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLLLLRRRR and one period](../../images/LRLLRLRRLLLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 96,365,075,980 | 96,365,075,981 | 96,365,075,981 | 3,032 | (-12, +12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRRLLLLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLLLLRRRR.lean) proves continuation given the entrance at move 96,365,075,981. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLLLLRRRR/highway`, `LRLLRLRRLLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLLLLRRRR 3032 -12 12 96365075981
```
<!-- /claim-evidence -->
