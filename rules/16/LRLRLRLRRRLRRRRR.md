# LRLRLRLRRRLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/99ef7ea5fb46461677f1.html#t-797e6c28bb775050b9dc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRRLRRRRR and one period](../../images/LRLRLRLRRRLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,993,374,625 | 1,993,374,626 | 1,993,374,626 | 690 | (-1, +7) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRRRLRRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRRLRRRRR.lean) proves continuation given the entrance at move 1,993,374,626. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRLRRRRR/highway`, `LRLRLRLRRRLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRLRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRLRRRRR 690 -1 7 1993374626
```
<!-- /claim-evidence -->
