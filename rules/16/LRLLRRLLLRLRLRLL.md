# LRLLRRLLLRLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLLRLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/95fb1d09e6508bac03f1.html#t-87b86e486fb48aac320f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLLRLRLRLL and one period](../../images/LRLLRRLLLRLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 54,182,031,325 | 54,182,031,326 | 54,182,031,450 | 264 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLLLRLRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLLRLRLRLL.lean) proves continuation given the entrance at move 54,182,031,450. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLLRLRLRLL/highway`, `LRLLRRLLLRLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLLRLRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLLRLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLLRLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLLRLRLRLL 264 2 2 54182031450
```
<!-- /claim-evidence -->
