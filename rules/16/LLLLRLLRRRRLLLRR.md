# LLLLRLLRRRRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRRRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f5e05a5cca86295f3f8e.html#t-197c2ba51feff6205f8b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRRRLLLRR and one period](../../images/LLLLRLLRRRRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,003,832,299 | 5,003,832,300 | 5,003,832,300 | 388 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLRRRRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRRRLLLRR.lean) proves continuation given the entrance at move 5,003,832,300. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRRRLLLRR/highway`, `LLLLRLLRRRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRRRLLLRR 388 2 -2 5003832300
```
<!-- /claim-evidence -->
