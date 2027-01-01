# LRLLRRLRLLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/072a0bded48e4577e35a.html#t-a40e7d79e189ab9aad9b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRLLRLLRRL and one period](../../images/LRLLRRLRLLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 29,306,609,192 | 29,306,609,193 | 29,306,609,195 | 7,240 | (+4, -20) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRLLRLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRLLRLLRRL.lean) proves continuation given the entrance at move 29,306,609,195. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLLRLLRRL/highway`, `LRLLRRLRLLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLLRLLRRL 7240 4 -20 29306609195
```
<!-- /claim-evidence -->
