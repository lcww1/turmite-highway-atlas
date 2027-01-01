# LRLRRLRLRRLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRRLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5391f1557a93c83963bd.html#t-751a5d6be37986bade52) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLRRLLRRRR and one period](../../images/LRLRRLRLRRLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 27,775,931,293 | 27,775,931,294 | 27,775,931,295 | 380 | (+0, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLRLRRLLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLRRLLRRRR.lean) proves continuation given the entrance at move 27,775,931,295. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRRLLRRRR/highway`, `LRLRRLRLRRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRRLLRRRR 380 0 -4 27775931295
```
<!-- /claim-evidence -->
