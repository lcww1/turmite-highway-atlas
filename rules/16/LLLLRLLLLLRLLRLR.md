# LLLLRLLLLLRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLLLRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fa6e533174ef93895e04.html#t-9e647b98ce6999f075e6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLLLRLLRLR and one period](../../images/LLLLRLLLLLRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,343,096,536 | 1,343,096,537 | 1,343,096,741 | 3,460 | (-18, +18) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLLLLRLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLLLRLLRLR.lean) proves continuation given the entrance at move 1,343,096,741. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLLLRLLRLR/highway`, `LLLLRLLLLLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLLLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLLLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLLLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLLLRLLRLR 3460 -18 18 1343096741
```
<!-- /claim-evidence -->
