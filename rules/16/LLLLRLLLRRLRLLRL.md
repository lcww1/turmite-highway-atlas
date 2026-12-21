# LLLLRLLLRRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c538872ead0e1168a9da.html#t-d612ba20500ddee5d017) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRRLRLLRL and one period](../../images/LLLLRLLLRRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,350,094,886 | 1,350,094,887 | 1,350,094,914 | 484 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLLRRLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRRLRLLRL.lean) proves continuation given the entrance at move 1,350,094,914. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRRLRLLRL/highway`, `LLLLRLLLRRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRRLRLLRL 484 2 -2 1350094914
```
<!-- /claim-evidence -->
