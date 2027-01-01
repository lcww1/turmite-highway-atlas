# LRLRLRRRRRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRRRRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d08833ea20ec9a394d7e.html#t-47c337871bf8ce0fe458) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRRRRLRLLLR and one period](../../images/LRLRLRRRRRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 67,410,543,190 | 67,410,543,191 | 67,410,543,400 | 232 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRRRRLRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRRRRLRLLLR.lean) proves continuation given the entrance at move 67,410,543,400. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRRRRLRLLLR/highway`, `LRLRLRRRRRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRRRRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRRRRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRRRRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRRRRLRLLLR 232 2 2 67410543400
```
<!-- /claim-evidence -->
