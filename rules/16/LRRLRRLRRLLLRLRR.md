# LRRLRRLRRLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRLRRLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3dbb5d88ac54047b8495.html#t-3ee8807189c9262f3e9a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRRLRRLLLRLRR and one period](../../images/LRRLRRLRRLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 89,319,110,205 | 89,319,110,206 | 89,319,110,207 | 7,992 | (+20, +20) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRLRRLLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRRLRRLLLRLRR.lean) proves continuation given the entrance at move 89,319,110,207. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRLRRLLLRLRR/highway`, `LRRLRRLRRLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRLRRLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LRRLRRLRRLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRLRRLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRLRRLLLRLRR 7992 20 20 89319110207
```
<!-- /claim-evidence -->
