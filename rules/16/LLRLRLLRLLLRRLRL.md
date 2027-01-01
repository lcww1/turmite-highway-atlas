# LLRLRLLRLLLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLLLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/47aad3c3bd2d5e2b44db.html#t-8020c58e7e2f66b2d26c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLLLRRLRL and one period](../../images/LLRLRLLRLLLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 18,302,027,544 | 18,302,027,545 | 18,302,027,549 | 304 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRLLLRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLLLRRLRL.lean) proves continuation given the entrance at move 18,302,027,549. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLLLRRLRL/highway`, `LLRLRLLRLLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLLLRRLRL 304 2 -2 18302027549
```
<!-- /claim-evidence -->
