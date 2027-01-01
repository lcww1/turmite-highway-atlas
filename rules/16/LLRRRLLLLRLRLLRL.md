# LLRRRLLLLRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/363103d3fc79d7a3126d.html#t-56d5884110bb60e40db3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLLRLRLLRL and one period](../../images/LLRRRLLLLRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 58,454,210,138 | 58,454,210,139 | 58,454,210,140 | 268 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLLLRLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLLRLRLLRL.lean) proves continuation given the entrance at move 58,454,210,140. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLRLRLLRL/highway`, `LLRRRLLLLRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLRLRLLRL 268 -2 2 58454210140
```
<!-- /claim-evidence -->
