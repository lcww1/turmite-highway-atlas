# LRLRLRLRLLLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRLLLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a386d46333ccd0fd900c.html#t-e349ac0b57cce12ef6e2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRLLLLRRLR and one period](../../images/LRLRLRLRLLLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 13,411,481,279 | 13,411,481,280 | 13,411,481,280 | 1,124 | (-12, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRLLLLRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRLLLLRRLR.lean) proves continuation given the entrance at move 13,411,481,280. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRLLLLRRLR/highway`, `LRLRLRLRLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRLLLLRRLR 1124 -12 -8 13411481280
```
<!-- /claim-evidence -->
