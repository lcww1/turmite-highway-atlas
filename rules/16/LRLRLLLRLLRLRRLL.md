# LRLRLLLRLLRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRLLRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0975ab8efe31505b3986.html#t-cee52f5c8fddb1a9737d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLRLLRLRRLL and one period](../../images/LRLRLLLRLLRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 44,611,980,182 | 44,611,980,183 | 44,611,980,183 | 236 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLRLLRLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLRLLRLRRLL.lean) proves continuation given the entrance at move 44,611,980,183. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRLLRLRRLL/highway`, `LRLRLLLRLLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRLLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRLLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRLLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRLLRLRRLL 236 -2 2 44611980183
```
<!-- /claim-evidence -->
