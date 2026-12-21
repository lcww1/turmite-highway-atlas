# LLLRLLRLLLLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fd60688cf58e0363daf9.html#t-7ea1e5bd8795e9238a6d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLLLRLRLR and one period](../../images/LLLRLLRLLLLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,278,603,112 | 2,278,603,113 | 2,278,603,114 | 332 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLLLLRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLLLRLRLR.lean) proves continuation given the entrance at move 2,278,603,114. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLLRLRLR/highway`, `LLLRLLRLLLLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLLRLRLR 332 2 -2 2278603114
```
<!-- /claim-evidence -->
