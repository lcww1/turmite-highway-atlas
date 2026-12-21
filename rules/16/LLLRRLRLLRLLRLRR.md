# LLLRRLRLLRLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLRLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c79eaf3dc2445facdaf7.html#t-3c18a3e933cdd1323db3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRLLRLLRLRR and one period](../../images/LLLRRLRLLRLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,729,992,895 | 2,729,992,896 | 2,729,992,949 | 180 | (+0, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLRLLRLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLLRLLRLRR.lean) proves continuation given the entrance at move 2,729,992,949. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLRLLRLRR/highway`, `LLLRRLRLLRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLRLLRLRR 180 0 -2 2729992949
```
<!-- /claim-evidence -->
