# LRLLRRLLLRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLLRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2aa4af36ce886dbd82a8.html#t-f96d0b6a7290ac3f75a1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLLRLRLLLR and one period](../../images/LRLLRRLLLRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,475,262,389 | 3,475,262,390 | 3,475,262,402 | 700 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLLLRLRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLLRLRLLLR.lean) proves continuation given the entrance at move 3,475,262,402. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLLRLRLLLR/highway`, `LRLLRRLLLRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLLRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLLRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLLRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLLRLRLLLR 700 -4 -4 3475262402
```
<!-- /claim-evidence -->
