# LLLLRLRLRLLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLRLLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/605b2f913e2e161a7eda.html#t-ade1a0e6561f2555b046) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRLRLLLLLRR and one period](../../images/LLLLRLRLRLLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 51,979,670,272 | 51,979,670,273 | 51,979,670,349 | 588 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRLRLLLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRLRLLLLLRR.lean) proves continuation given the entrance at move 51,979,670,349. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLRLLLLLRR/highway`, `LLLLRLRLRLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLRLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLRLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLRLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLRLLLLLRR 588 -2 -2 51979670349
```
<!-- /claim-evidence -->
