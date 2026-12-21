# LLLRLRRRRRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRRRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b04a02359c19e64bd25e.html#t-7b8c91c363e5dca069ff) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRRRRLLLLRR and one period](../../images/LLLRLRRRRRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,408,745,558 | 1,408,745,559 | 1,408,745,565 | 304 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRRRRLLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRRRRLLLLRR.lean) proves continuation given the entrance at move 1,408,745,565. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRRRLLLLRR/highway`, `LLLRLRRRRRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRRRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRRRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRRRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRRRLLLLRR 304 2 2 1408745565
```
<!-- /claim-evidence -->
