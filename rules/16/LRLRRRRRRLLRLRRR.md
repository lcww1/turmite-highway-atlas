# LRLRRRRRRLLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRRRLLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-a285a0cc97a9e6bb266f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRRRRLLRLRRR and one period](../../images/LRLRRRRRRLLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 70,690,577,279 | 70,690,577,280 | 70,690,577,280 | 516 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRRRRLLRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRRRRLLRLRRR.lean) proves continuation given the entrance at move 70,690,577,280. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRRRLLRLRRR/highway`, `LRLRRRRRRLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRRRLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRRRLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRRRLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRRRLLRLRRR 516 2 2 70690577280
```
<!-- /claim-evidence -->
