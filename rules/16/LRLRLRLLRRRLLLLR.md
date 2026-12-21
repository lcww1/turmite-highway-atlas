# LRLRLRLLRRRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRRRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d92f571f41a22cd0823e.html#t-a37bf402f25516f5dfa1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRRRLLLLR and one period](../../images/LRLRLRLLRRRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,158,218,101 | 1,158,218,102 | 1,158,218,102 | 208 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLLRRRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRRRLLLLR.lean) proves continuation given the entrance at move 1,158,218,102. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRRRLLLLR/highway`, `LRLRLRLLRRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRRRLLLLR 208 -2 -2 1158218102
```
<!-- /claim-evidence -->
