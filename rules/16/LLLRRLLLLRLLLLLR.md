# LLLRRLLLLRLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLLLRLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-7d7222893ef877a805bc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLLLRLLLLLR and one period](../../images/LLLRRLLLLRLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 17,614,322,987 | 17,614,322,988 | 17,614,323,519 | 536 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLLLLRLLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLLLRLLLLLR.lean) proves continuation given the entrance at move 17,614,323,519. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLLLRLLLLLR/highway`, `LLLRRLLLLRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLLLRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLLLLRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLLLRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLLLRLLLLLR 536 -2 -2 17614323519
```
<!-- /claim-evidence -->
