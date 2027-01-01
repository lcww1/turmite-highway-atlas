# LLRRLLRLLLLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRLLLLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-bf618e706eb45d2e6869) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRLLLLRLRLL and one period](../../images/LLRRLLRLLLLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 45,323,085,401 | 45,323,085,402 | 45,323,085,407 | 180 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLRLLLLRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRLLLLRLRLL.lean) proves continuation given the entrance at move 45,323,085,407. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRLLLLRLRLL/highway`, `LLRRLLRLLLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRLLLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRLLLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRLLLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRLLLLRLRLL 180 -2 2 45323085407
```
<!-- /claim-evidence -->
