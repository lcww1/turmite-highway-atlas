# LRLRRRRLLLLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLLLLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-57451b6a31208f7a286b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRRLLLLRLRRR and one period](../../images/LRLRRRRLLLLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,672,631,318 | 5,672,631,319 | 5,672,631,319 | 868 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRRLLLLRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRRLLLLRLRRR.lean) proves continuation given the entrance at move 5,672,631,319. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLLLLRLRRR/highway`, `LRLRRRRLLLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLLLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLLLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLLLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLLLLRLRRR 868 4 4 5672631319
```
<!-- /claim-evidence -->
