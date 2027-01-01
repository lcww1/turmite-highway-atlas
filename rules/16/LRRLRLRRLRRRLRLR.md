# LRRLRLRRLRRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLRRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c8c0c33c91d017a790f7.html#t-cb9239df9b2c4465fb90) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRRLRRRLRLR and one period](../../images/LRRLRLRRLRRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 33,679,941,820 | 33,679,941,821 | 33,679,941,828 | 268 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRRLRRRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRRLRRRLRLR.lean) proves continuation given the entrance at move 33,679,941,828. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLRRRLRLR/highway`, `LRRLRLRRLRRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLRRRLRLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLRRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLRRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLRRRLRLR 268 2 2 33679941828
```
<!-- /claim-evidence -->
