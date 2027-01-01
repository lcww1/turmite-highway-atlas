# LRLRLLLLRRLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLLRRLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/599a2d247885bae08d69.html#t-d531d142c1d8c2198f26) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLLRRLRRRRR and one period](../../images/LRLRLLLLRRLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 15,052,028,816 | 15,052,028,817 | 15,052,028,849 | 216 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLLRRLRRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLLRRLRRRRR.lean) proves continuation given the entrance at move 15,052,028,849. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLLRRLRRRRR/highway`, `LRLRLLLLRRLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLLRRLRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLLRRLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLLRRLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLLRRLRRRRR 216 2 2 15052028849
```
<!-- /claim-evidence -->
