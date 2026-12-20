# LLLLLRLLLLRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLLRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/09f88faf79feb886517a.html#t-f8148fcc976d1f5daca5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLLLRRRLRR and one period](../../images/LLLLLRLLLLRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 383,694,025 | 383,694,026 | 383,694,062 | 1,112 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLLLRRRLRR.lean) proves continuation given the entrance at move 383,694,062. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLLRRRLRR/highway`, `LLLLLRLLLLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLLRRRLRR 1112 2 -2 383694062
```
<!-- /claim-evidence -->
