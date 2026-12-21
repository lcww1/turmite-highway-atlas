# LRLRRRLRLRRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLRRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f68b34862613589adbaa.html#t-7555b3639ca30764ac4b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRLRRRRLRR and one period](../../images/LRLRRRLRLRRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,046,396,197 | 1,046,396,198 | 1,046,396,630 | 980 | (-2, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRLRRRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRLRRRRLRR.lean) proves continuation given the entrance at move 1,046,396,630. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLRRRRLRR/highway`, `LRLRRRLRLRRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLRRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLRRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLRRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLRRRRLRR 980 -2 -6 1046396630
```
<!-- /claim-evidence -->
