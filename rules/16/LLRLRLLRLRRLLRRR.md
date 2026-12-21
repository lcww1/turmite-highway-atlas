# LLRLRLLRLRRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/44cd629aa795c2f342d8.html#t-d96b1ec7fa7a08e0770b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLRRLLRRR and one period](../../images/LLRLRLLRLRRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,045,232,453 | 2,045,232,454 | 2,045,232,542 | 188 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRLRRLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLRRLLRRR.lean) proves continuation given the entrance at move 2,045,232,542. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRRLLRRR/highway`, `LLRLRLLRLRRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRRLLRRR 188 -2 -2 2045232542
```
<!-- /claim-evidence -->
