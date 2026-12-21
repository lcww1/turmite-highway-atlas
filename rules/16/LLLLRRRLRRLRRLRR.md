# LLLLRRRLRRLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLRRLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/abef33f497b1d87950c0.html#t-7e9f73c6c5a8649ab20a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLRRLRRLRR and one period](../../images/LLLLRRRLRRLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,288,483,199 | 3,288,483,200 | 3,288,483,746 | 1,200 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRLRRLRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLRRLRRLRR.lean) proves continuation given the entrance at move 3,288,483,746. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLRRLRRLRR/highway`, `LLLLRRRLRRLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLRRLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLRRLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLRRLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLRRLRRLRR 1200 -6 6 3288483746
```
<!-- /claim-evidence -->
