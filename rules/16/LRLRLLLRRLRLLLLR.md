# LRLRLLLRRLRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRRLRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2f5f6a72d34e372b2438.html#t-8249e86ab828f5a1f491) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLRRLRLLLLR and one period](../../images/LRLRLLLRRLRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 22,027,487,038 | 22,027,487,039 | 22,027,487,039 | 544 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLRRLRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLRRLRLLLLR.lean) proves continuation given the entrance at move 22,027,487,039. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRRLRLLLLR/highway`, `LRLRLLLRRLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRRLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRRLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRRLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRRLRLLLLR 544 4 -4 22027487039
```
<!-- /claim-evidence -->
