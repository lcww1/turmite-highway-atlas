# LRLLLRRRLRRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRRRLRRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/95fb1d09e6508bac03f1.html#t-de27c0d78affc7c6abf4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRRRLRRLLLRR and one period](../../images/LRLLLRRRLRRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,986,504,868 | 1,986,504,869 | 1,986,504,881 | 288 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRRRLRRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRRRLRRLLLRR.lean) proves continuation given the entrance at move 1,986,504,881. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRRRLRRLLLRR/highway`, `LRLLLRRRLRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRRRLRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLLLRRRLRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRRRLRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRRRLRRLLLRR 288 -2 -2 1986504881
```
<!-- /claim-evidence -->
