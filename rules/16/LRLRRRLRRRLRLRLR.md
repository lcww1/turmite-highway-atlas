# LRLRRRLRRRLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRRLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/48104f950bd79f82ad15.html#t-33f76e1fce703d122d7d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRRRLRLRLR and one period](../../images/LRLRRRLRRRLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 14,873,704,643 | 14,873,704,644 | 14,873,704,648 | 338 | (-1, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRRRLRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRRRLRLRLR.lean) proves continuation given the entrance at move 14,873,704,648. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRRLRLRLR/highway`, `LRLRRRLRRRLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRRLRLRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRRLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRRLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRRLRLRLR 338 -1 -3 14873704648
```
<!-- /claim-evidence -->
