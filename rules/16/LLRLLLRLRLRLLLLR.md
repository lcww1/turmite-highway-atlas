# LLRLLLRLRLRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLRLRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/36409eb7765ada0df810.html#t-3530c210c124b11e1679) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRLRLRLLLLR and one period](../../images/LLRLLLRLRLRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 16,278,746,145 | 16,278,746,146 | 16,278,746,146 | 2,220 | (+8, +8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLRLRLRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRLRLRLLLLR.lean) proves continuation given the entrance at move 16,278,746,146. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLRLRLLLLR/highway`, `LLRLLLRLRLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLRLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLRLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLRLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLRLRLLLLR 2220 8 8 16278746146
```
<!-- /claim-evidence -->
