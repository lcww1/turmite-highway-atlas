# LRLLRLRRRLRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRRLRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f4427b3d5a387e76744e.html#t-55d9cce4fbf894fe4ad4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRRLRRLRRL and one period](../../images/LRLLRLRRRLRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,425,145,023 | 2,425,145,024 | 2,425,145,025 | 1,908 | (-12, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRRRLRRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRRLRRLRRL.lean) proves continuation given the entrance at move 2,425,145,025. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRRLRRLRRL/highway`, `LRLLRLRRRLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRRLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRRLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRRLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRRLRRLRRL 1908 -12 0 2425145025
```
<!-- /claim-evidence -->
