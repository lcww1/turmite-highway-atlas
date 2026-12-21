# LLLRRRLRRRRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRRRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-91fe433219bef23daa9a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRRRRLRRRR and one period](../../images/LLLRRRLRRRRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,016,741,581 | 3,016,741,582 | 3,016,741,609 | 138 | (-1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLRRRRLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRRRRLRRRR.lean) proves continuation given the entrance at move 3,016,741,609. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRRRLRRRR/highway`, `LLLRRRLRRRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRRRLRRRR 138 -1 1 3016741609
```
<!-- /claim-evidence -->
