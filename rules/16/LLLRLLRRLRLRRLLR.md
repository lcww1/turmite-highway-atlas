# LLLRLLRRLRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/81f69c3a6c8053a35e92.html#t-4ddfe8f2424df84c4014) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRLRRLLR and one period](../../images/LLLRLLRRLRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,438,088,706 | 6,438,088,707 | 6,438,088,707 | 400 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRRLRLRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRLRRLLR.lean) proves continuation given the entrance at move 6,438,088,707. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLRRLLR/highway`, `LLLRLLRRLRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLRRLLR 400 2 2 6438088707
```
<!-- /claim-evidence -->
