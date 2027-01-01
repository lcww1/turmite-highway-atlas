# LRLLRRLLRLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLRLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9fc21ab4e670d4967b0c.html#t-104346c5cede171559de) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLRLRLLLRR and one period](../../images/LRLLRRLLRLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 52,298,425,017 | 52,298,425,018 | 52,298,425,018 | 2,536 | (+14, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLLRLRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLRLRLLLRR.lean) proves continuation given the entrance at move 52,298,425,018. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLRLRLLLRR/highway`, `LRLLRRLLRLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLRLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLRLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLRLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLRLRLLLRR 2536 14 -2 52298425018
```
<!-- /claim-evidence -->
