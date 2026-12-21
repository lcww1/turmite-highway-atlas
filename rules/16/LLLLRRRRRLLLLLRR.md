# LLLLRRRRRLLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRRRLLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5e8bcc88cd2432ed337c.html#t-80477f5cff7eb75793e0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRRRLLLLLRR and one period](../../images/LLLLRRRRRLLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,630,989,710 | 4,630,989,711 | 4,630,989,711 | 2,932 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRRRLLLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRRRLLLLLRR.lean) proves continuation given the entrance at move 4,630,989,711. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRRLLLLLRR/highway`, `LLLLRRRRRLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRRLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRRLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRRLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRRLLLLLRR 2932 -6 -6 4630989711
```
<!-- /claim-evidence -->
