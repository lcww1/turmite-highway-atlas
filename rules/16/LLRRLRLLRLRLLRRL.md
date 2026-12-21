# LLRRLRLLRLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5240ebe0b9db1485e85e.html#t-1571508b182ede0a58ca) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLRLRLLRRL and one period](../../images/LLRRLRLLRLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,105,741,344 | 6,105,741,345 | 6,105,741,349 | 244 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLLRLRLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLRLRLLRRL.lean) proves continuation given the entrance at move 6,105,741,349. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRLRLLRRL/highway`, `LLRRLRLLRLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRLRLLRRL 244 2 -2 6105741349
```
<!-- /claim-evidence -->
