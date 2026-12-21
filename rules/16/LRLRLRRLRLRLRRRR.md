# LRLRLRRLRLRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRLRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8823b23959204e026f92.html#t-c638e28169113a927c73) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLRLRLRRRR and one period](../../images/LRLRLRRLRLRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,101,281,019 | 1,101,281,020 | 1,101,281,085 | 330 | (-3, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRLRLRLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLRLRLRRRR.lean) proves continuation given the entrance at move 1,101,281,085. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRLRLRRRR/highway`, `LRLRLRRLRLRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRLRLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRLRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRLRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRLRLRRRR 330 -3 1 1101281085
```
<!-- /claim-evidence -->
