# LLRLRLLRLLRRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLLRRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/461c317cf1fb956acc54.html#t-a1288c90a94e190aab22) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLLRRRRLR and one period](../../images/LLRLRLLRLLRRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,144,916,724 | 4,144,916,725 | 4,144,916,825 | 232 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRLLRRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLLRRRRLR.lean) proves continuation given the entrance at move 4,144,916,825. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLLRRRRLR/highway`, `LLRLRLLRLLRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLLRRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLLRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLLRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLLRRRRLR 232 -2 -2 4144916825
```
<!-- /claim-evidence -->
