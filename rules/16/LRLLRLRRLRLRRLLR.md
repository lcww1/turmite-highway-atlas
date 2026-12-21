# LRLLRLRRLRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/20a76562b669bda0c072.html#t-61140d1e9e1146e60c6d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLRLRRLLR and one period](../../images/LRLLRLRRLRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,481,385,077 | 2,481,385,078 | 2,481,385,078 | 420 | (-4, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRRLRLRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLRLRRLLR.lean) proves continuation given the entrance at move 2,481,385,078. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLRLRRLLR/highway`, `LRLLRLRRLRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLRLRRLLR 420 -4 2 2481385078
```
<!-- /claim-evidence -->
