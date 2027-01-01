# LLRRLRRRRRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRRRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html#t-6ebb737a17746812e4af) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRRRLRLLRR and one period](../../images/LLRRLRRRRRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 30,982,681,135 | 30,982,681,136 | 30,982,681,136 | 212 | (-2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRRRRLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRRRLRLLRR.lean) proves continuation given the entrance at move 30,982,681,136. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRRRLRLLRR/highway`, `LLRRLRRRRRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRRRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRRRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRRRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRRRLRLLRR 212 -2 0 30982681136
```
<!-- /claim-evidence -->
