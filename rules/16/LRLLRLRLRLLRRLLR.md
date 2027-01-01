# LRLLRLRLRLLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRLRLLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3c8411751fa202dbe6ab.html#t-1609035b8bb87b7cf882) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRLRLLRRLLR and one period](../../images/LRLLRLRLRLLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 41,151,341,120 | 41,151,341,121 | 41,151,341,122 | 6,302 | (-15, -23) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRLRLLRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRLRLLRRLLR.lean) proves continuation given the entrance at move 41,151,341,122. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRLRLLRRLLR/highway`, `LRLLRLRLRLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRLRLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRLRLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRLRLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRLRLLRRLLR 6302 -15 -23 41151341122
```
<!-- /claim-evidence -->
