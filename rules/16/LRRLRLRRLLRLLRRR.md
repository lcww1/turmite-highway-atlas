# LRRLRLRRLLRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLLRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f5ba9dd46b1edfb86b7a.html#t-bc86b3f307ec34fdfcc6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRRLLRLLRRR and one period](../../images/LRRLRLRRLLRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,640,149,476 | 6,640,149,477 | 6,640,149,483 | 668 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRRLLRLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRRLLRLLRRR.lean) proves continuation given the entrance at move 6,640,149,483. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLLRLLRRR/highway`, `LRRLRLRRLLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLLRLLRRR 668 -6 6 6640149483
```
<!-- /claim-evidence -->
