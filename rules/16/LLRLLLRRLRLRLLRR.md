# LLRLLLRRLRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRLRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c1bedf9c8742b7c49d57.html#t-c4f3d071843295ef62a9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRRLRLRLLRR and one period](../../images/LLRLLLRRLRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 72,329,517,328 | 72,329,517,329 | 72,329,517,330 | 396 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLRRLRLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRRLRLRLLRR.lean) proves continuation given the entrance at move 72,329,517,330. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRLRLRLLRR/highway`, `LLRLLLRRLRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRLRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRLRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRLRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRLRLRLLRR 396 -2 -2 72329517330
```
<!-- /claim-evidence -->
