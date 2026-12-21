# LLLRRLRLLLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-c4ae0890f10e36ded468) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRLLLRLLLRR and one period](../../images/LLLRRLRLLLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,645,721,680 | 3,645,721,681 | 3,645,721,681 | 138 | (+1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLRLLLRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLLLRLLLRR.lean) proves continuation given the entrance at move 3,645,721,681. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLLRLLLRR/highway`, `LLLRRLRLLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLLRLLLRR 138 1 -1 3645721681
```
<!-- /claim-evidence -->
