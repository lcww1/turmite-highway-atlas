# LRRLRLRLRLRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRLRLRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0975ab8efe31505b3986.html#t-307a6cf4035617e62d9d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRLRLRRLLLR and one period](../../images/LRRLRLRLRLRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,435,380,480 | 6,435,380,481 | 6,435,380,481 | 180 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRLRLRRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRLRLRRLLLR.lean) proves continuation given the entrance at move 6,435,380,481. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRLRLRRLLLR/highway`, `LRRLRLRLRLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRLRLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRLRLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRLRLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRLRLRRLLLR 180 2 -2 6435380481
```
<!-- /claim-evidence -->
