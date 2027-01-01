# LLRRLLRLLRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRLLRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/63c75302bd763cf9320b.html#t-5d1b488c98f8ee3bab1b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRLLRLLLLRR and one period](../../images/LLRRLLRLLRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 12,830,876,111 | 12,830,876,112 | 12,830,876,389 | 700 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLRLLRLLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRLLRLLLLRR.lean) proves continuation given the entrance at move 12,830,876,389. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRLLRLLLLRR/highway`, `LLRRLLRLLRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRLLRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLLRLLRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRLLRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRLLRLLLLRR 700 2 2 12830876389
```
<!-- /claim-evidence -->
