# LLLLLLRLRRLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLRRLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-1ce96999de9ee123424d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRLRRLLLRRR and one period](../../images/LLLLLLRLRRLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,047,887,606 | 3,047,887,607 | 3,047,887,608 | 166 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLRLRRLLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRLRRLLLRRR.lean) proves continuation given the entrance at move 3,047,887,608. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLRRLLLRRR/highway`, `LLLLLLRLRRLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLRRLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLRRLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLRRLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLRRLLLRRR 166 -1 -1 3047887608
```
<!-- /claim-evidence -->
