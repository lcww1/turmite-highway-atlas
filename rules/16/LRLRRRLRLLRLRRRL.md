# LRLRRRLRLLRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLLRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/590a4c0eb9a8ac3bbc7f.html#t-1ee4679ccd89efa920b9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRLLRLRRRL and one period](../../images/LRLRRRLRLLRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 77,780,321,196 | 77,780,321,197 | 77,780,321,198 | 776 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRLLRLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRLLRLRRRL.lean) proves continuation given the entrance at move 77,780,321,198. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLLRLRRRL/highway`, `LRLRRRLRLLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLLRLRRRL 776 4 -4 77780321198
```
<!-- /claim-evidence -->
