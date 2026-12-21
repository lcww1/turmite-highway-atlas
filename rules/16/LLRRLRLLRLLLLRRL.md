# LLRRLRLLRLLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRLLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ea8722f0ede9ff9664c5.html#t-f35bb28cfc3abc27d116) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLRLLLLRRL and one period](../../images/LLRRLRLLRLLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,968,638,276 | 6,968,638,277 | 6,968,638,277 | 218 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLLRLLLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLRLLLLRRL.lean) proves continuation given the entrance at move 6,968,638,277. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRLLLLRRL/highway`, `LLRRLRLLRLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRLLLLRRL 218 -1 -1 6968638277
```
<!-- /claim-evidence -->
