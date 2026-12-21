# LLLLRLLRRRLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRRLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b26f1cb3fefee1e362d7.html#t-aacaaf04c5952b23abc8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRRLLLRRL and one period](../../images/LLLLRLLRRRLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,661,204,063 | 1,661,204,064 | 1,661,204,384 | 516 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLRRRLLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRRLLLRRL.lean) proves continuation given the entrance at move 1,661,204,384. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRRLLLRRL/highway`, `LLLLRLLRRRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRRLLLRRL 516 2 -2 1661204384
```
<!-- /claim-evidence -->
