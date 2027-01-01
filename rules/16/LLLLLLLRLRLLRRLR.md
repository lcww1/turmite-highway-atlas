# LLLLLLLRLRLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRLRLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fa8e8361f250cd8211bf.html#t-884a22bb9252297d9a67) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRLRLLRRLR and one period](../../images/LLLLLLLRLRLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 36,346,773,094 | 36,346,773,095 | 36,346,773,099 | 1,196 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLRLRLLRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRLRLLRRLR.lean) proves continuation given the entrance at move 36,346,773,099. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRLRLLRRLR/highway`, `LLLLLLLRLRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRLRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRLRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRLRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRLRLLRRLR 1196 4 -4 36346773099
```
<!-- /claim-evidence -->
