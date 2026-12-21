# LRLRRRLRRLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6e06f887444eaeac47cc.html#t-02e2e9fb559aa10a904e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRRLLLRLRR and one period](../../images/LRLRRRLRRLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,124,434,779 | 1,124,434,780 | 1,124,434,782 | 2,012 | (+8, +8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRRLLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRRLLLRLRR.lean) proves continuation given the entrance at move 1,124,434,782. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLLLRLRR/highway`, `LRLRRRLRRLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLLLRLRR 2012 8 8 1124434782
```
<!-- /claim-evidence -->
