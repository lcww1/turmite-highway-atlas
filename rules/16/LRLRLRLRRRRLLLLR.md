# LRLRLRLRRRRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3973a75348d52af72526.html#t-b87f516ed4e1dcd742da) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRRRLLLLR and one period](../../images/LRLRLRLRRRRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,176,145,518 | 1,176,145,519 | 1,176,145,527 | 228 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRRRRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRRRLLLLR.lean) proves continuation given the entrance at move 1,176,145,527. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRRLLLLR/highway`, `LRLRLRLRRRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRRLLLLR 228 -2 -2 1176145527
```
<!-- /claim-evidence -->
