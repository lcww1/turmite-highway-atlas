# LLLRLRRRLRLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRLRLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b83c3b82ac50864d000f.html#t-c309a6a6dbeb032455a4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRRLRLRLRRR and one period](../../images/LLLRLRRRLRLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,485,908,167 | 1,485,908,168 | 1,485,908,170 | 196 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRRLRLRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRRLRLRLRRR.lean) proves continuation given the entrance at move 1,485,908,170. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRLRLRLRRR/highway`, `LLLRLRRRLRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRLRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRLRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRLRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRLRLRLRRR 196 2 -2 1485908170
```
<!-- /claim-evidence -->
