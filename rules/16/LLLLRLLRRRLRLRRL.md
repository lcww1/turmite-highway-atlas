# LLLLRLLRRRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3df1b2f11fd4f8af9a51.html#t-1fcd83325a6e02c8ead8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRRLRLRRL and one period](../../images/LLLLRLLRRRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 15,957,663,135 | 15,957,663,136 | 15,957,663,136 | 356 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLRRRLRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRRLRLRRL.lean) proves continuation given the entrance at move 15,957,663,136. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRRLRLRRL/highway`, `LLLLRLLRRRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRRLRLRRL 356 -2 2 15957663136
```
<!-- /claim-evidence -->
