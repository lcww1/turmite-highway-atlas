# LRLLRRRLRRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRRLRRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/602d6f9644d39fb09fd4.html#t-cb659fe9e52dfc9e5e87) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRRLRRLLLLRR and one period](../../images/LRLLRRRLRRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 7,242,483,656 | 7,242,483,657 | 7,242,484,924 | 1,308 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRRLRRLLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRRLRRLLLLRR.lean) proves continuation given the entrance at move 7,242,484,924. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRRLRRLLLLRR/highway`, `LRLLRRRLRRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRRLRRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLLRRRLRRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRRLRRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRRLRRLLLLRR 1308 6 -6 7242484924
```
<!-- /claim-evidence -->
