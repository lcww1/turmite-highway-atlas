# LLLRLLRLRRLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4a4b161c1b834fef8157.html#t-7a6ecc49beb0b09b3aaf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRRLRRRRL and one period](../../images/LLLRLLRLRRLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 62,081,381,936 | 62,081,381,937 | 62,081,381,937 | 284 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLRRLRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRRLRRRRL.lean) proves continuation given the entrance at move 62,081,381,937. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRLRRRRL/highway`, `LLLRLLRLRRLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRLRRRRL 284 -2 -2 62081381937
```
<!-- /claim-evidence -->
