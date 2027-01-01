# LLLRLRRLLLLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLLLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a1bb80bffc1bebe28a20.html#t-16723609156a4a21bfb7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLLLLRRRRL and one period](../../images/LLLRLRRLLLLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 20,903,083,240 | 20,903,083,241 | 20,903,083,584 | 380 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRLLLLRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLLLLRRRRL.lean) proves continuation given the entrance at move 20,903,083,584. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLLLRRRRL/highway`, `LLLRLRRLLLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLLLRRRRL 380 -2 2 20903083584
```
<!-- /claim-evidence -->
