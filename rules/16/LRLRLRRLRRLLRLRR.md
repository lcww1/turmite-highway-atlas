# LRLRLRRLRRLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRRLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/35836be99a1e55b9d52f.html#t-fedd1bf375a34de676bd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLRRLLRLRR and one period](../../images/LRLRLRRLRRLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,520,936,193 | 6,520,936,194 | 6,520,936,194 | 648 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRLRRLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLRRLLRLRR.lean) proves continuation given the entrance at move 6,520,936,194. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRRLLRLRR/highway`, `LRLRLRRLRRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRRLLRLRR 648 -4 -4 6520936194
```
<!-- /claim-evidence -->
