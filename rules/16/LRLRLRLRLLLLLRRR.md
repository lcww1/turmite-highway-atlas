# LRLRLRLRLLLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRLLLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a386d46333ccd0fd900c.html#t-2c3d19696316d901cff6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRLLLLLRRR and one period](../../images/LRLRLRLRLLLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,162,021,832 | 2,162,021,833 | 2,162,021,833 | 1,124 | (+12, +8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRLLLLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRLLLLLRRR.lean) proves continuation given the entrance at move 2,162,021,833. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRLLLLLRRR/highway`, `LRLRLRLRLLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRLLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRLLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRLLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRLLLLLRRR 1124 12 8 2162021833
```
<!-- /claim-evidence -->
