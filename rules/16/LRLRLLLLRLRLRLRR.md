# LRLRLLLLRLRLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLLRLRLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7148cd0a1d042571a0bc.html#t-b11d838178e03235cce0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLLRLRLRLRR and one period](../../images/LRLRLLLLRLRLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 10,180,124,483 | 10,180,124,484 | 10,180,124,488 | 464 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLLRLRLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLLRLRLRLRR.lean) proves continuation given the entrance at move 10,180,124,488. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLLRLRLRLRR/highway`, `LRLRLLLLRLRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLLRLRLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLLRLRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLLRLRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLLRLRLRLRR 464 -4 -4 10180124488
```
<!-- /claim-evidence -->
