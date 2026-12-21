# LRLLRRLRRRRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRRRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b4a2b80cb04a6f785ac4.html#t-424f5628f591deb86ac9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRRRRRLLLR and one period](../../images/LRLLRRLRRRRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,777,067,777 | 1,777,067,778 | 1,777,068,473 | 1,180 | (+2, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRRRRRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRRRRRLLLR.lean) proves continuation given the entrance at move 1,777,068,473. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRRRRLLLR/highway`, `LRLLRRLRRRRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRRRRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRRRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRRRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRRRRLLLR 1180 2 -6 1777068473
```
<!-- /claim-evidence -->
