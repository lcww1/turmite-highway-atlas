# LLLRLLRRLRLRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/81f69c3a6c8053a35e92.html#t-2f1f0fc1156ec94abc30) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRLRLRLR and one period](../../images/LLLRLLRRLRLRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,367,284,738 | 1,367,284,739 | 1,367,284,740 | 400 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRRLRLRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRLRLRLR.lean) proves continuation given the entrance at move 1,367,284,740. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLRLRLR/highway`, `LLLRLLRRLRLRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLRLRLR 400 2 -2 1367284740
```
<!-- /claim-evidence -->
