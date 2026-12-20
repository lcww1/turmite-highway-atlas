# LRLRRLRLLRRRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLLRRRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5974342cb3f884712432.html#t-766af0399a3d7d858489) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLLRRRLLRR and one period](../../images/LRLRRLRLLRRRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 105,028,138 | 105,028,139 | 105,028,336 | 590 | (-5, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLLRRRLLRR.lean) proves continuation given the entrance at move 105,028,336. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLLRRRLLRR/highway`, `LRLRRLRLLRRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLLRRRLLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLLRRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLLRRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLLRRRLLRR 590 -5 -3 105028336
```
<!-- /claim-evidence -->
