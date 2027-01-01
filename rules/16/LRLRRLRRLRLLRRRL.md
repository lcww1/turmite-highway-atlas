# LRLRRLRRLRLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRLRLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0566c734ba489b1faa73.html#t-087a0141f88e841dbaec) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRLRLLRRRL and one period](../../images/LRLRRLRRLRLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 10,377,373,468 | 10,377,373,469 | 10,377,373,485 | 1,500 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLRRLRLLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRLRLLRRRL.lean) proves continuation given the entrance at move 10,377,373,485. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRLRLLRRRL/highway`, `LRLRRLRRLRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRLRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRLRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRLRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRLRLLRRRL 1500 -6 -6 10377373485
```
<!-- /claim-evidence -->
