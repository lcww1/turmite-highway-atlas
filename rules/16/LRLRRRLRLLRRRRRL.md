# LRLRRRLRLLRRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLLRRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d5c27b7d6da4892eabeb.html#t-2bb2bd96c864e1f38f9c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRLLRRRRRL and one period](../../images/LRLRRRLRLLRRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 13,515,494,082 | 13,515,494,083 | 13,515,494,083 | 450 | (-3, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRLLRRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRLLRRRRRL.lean) proves continuation given the entrance at move 13,515,494,083. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLLRRRRRL/highway`, `LRLRRRLRLLRRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLLRRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLLRRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLLRRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLLRRRRRL 450 -3 1 13515494083
```
<!-- /claim-evidence -->
