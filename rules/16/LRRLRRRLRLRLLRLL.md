# LRRLRRRLRLRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRRLRLRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html#t-1e1acd2b2246e662a924) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRRRLRLRLLRLL and one period](../../images/LRRLRRRLRLRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 77,467,903,098 | 77,467,903,099 | 77,467,903,099 | 204 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRRLRLRLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRRRLRLRLLRLL.lean) proves continuation given the entrance at move 77,467,903,099. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRRLRLRLLRLL/highway`, `LRRLRRRLRLRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRRLRLRLLRLL` in the evidence tables.

`python3 tools/evidence.py LRRLRRRLRLRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRRLRLRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRRLRLRLLRLL 204 -2 2 77467903099
```
<!-- /claim-evidence -->
