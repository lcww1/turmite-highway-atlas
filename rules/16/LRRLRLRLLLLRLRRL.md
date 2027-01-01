# LRRLRLRLLLLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRLLLLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0191c603a84b091da885.html#t-7c696b55f9b7ad7f7cba) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRLLLLRLRRL and one period](../../images/LRRLRLRLLLLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 95,846,848,266 | 95,846,848,267 | 95,846,848,267 | 248 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRLLLLRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRLLLLRLRRL.lean) proves continuation given the entrance at move 95,846,848,267. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRLLLLRLRRL/highway`, `LRRLRLRLLLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRLLLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRRLRLRLLLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRLLLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRLLLLRLRRL 248 2 2 95846848267
```
<!-- /claim-evidence -->
