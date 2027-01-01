# LRRLRLRLLLLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRLLLLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4acd72a80340f98e53e4.html#t-d09e8170adfbb62a83d1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRLLLLLLRLL and one period](../../images/LRRLRLRLLLLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 17,447,347,549 | 17,447,347,550 | 17,447,347,883 | 936 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRLLLLLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRLLLLLLRLL.lean) proves continuation given the entrance at move 17,447,347,883. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRLLLLLLRLL/highway`, `LRRLRLRLLLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRLLLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LRRLRLRLLLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRLLLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRLLLLLLRLL 936 4 4 17447347883
```
<!-- /claim-evidence -->
