# LLLLRRRRLLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRRLLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-d9723986f9e53ab543e6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRRLLLLRLRR and one period](../../images/LLLLRRRRLLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 77,522,272,987 | 77,522,272,988 | 77,522,273,455 | 480 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRRLLLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRRLLLLRLRR.lean) proves continuation given the entrance at move 77,522,273,455. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRLLLLRLRR/highway`, `LLLLRRRRLLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRLLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRLLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRLLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRLLLLRLRR 480 -2 -2 77522273455
```
<!-- /claim-evidence -->
