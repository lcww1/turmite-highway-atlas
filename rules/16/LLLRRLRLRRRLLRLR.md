# LLLRRLRLRRRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLRRRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-79ba9f76f15b57b7188e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRLRRRLLRLR and one period](../../images/LLLRRLRLRRRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 24,537,964,340 | 24,537,964,341 | 24,537,964,484 | 150 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLRLRRRLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLRRRLLRLR.lean) proves continuation given the entrance at move 24,537,964,484. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLRRRLLRLR/highway`, `LLLRRLRLRRRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLRRRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLRRRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLRRRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLRRRLLRLR 150 -1 -1 24537964484
```
<!-- /claim-evidence -->
