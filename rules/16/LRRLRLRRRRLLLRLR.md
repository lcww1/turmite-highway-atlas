# LRRLRLRRRRLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRRRLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/44cd629aa795c2f342d8.html#t-74b1a086fa971516dd50) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRRRRLLLRLR and one period](../../images/LRRLRLRRRRLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,733,286,964 | 5,733,286,965 | 5,733,286,965 | 208 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRRRRLLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRRRRLLLRLR.lean) proves continuation given the entrance at move 5,733,286,965. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRRRLLLRLR/highway`, `LRRLRLRRRRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRRRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRRRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRRRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRRRLLLRLR 208 -2 2 5733286965
```
<!-- /claim-evidence -->
