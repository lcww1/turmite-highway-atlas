# LRRRLRRRLRLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRRLRLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/605b2f913e2e161a7eda.html#t-9b5a5f16604ff8b86c58) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRRLRLLRLRR and one period](../../images/LRRRLRRRLRLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,061,308,031 | 3,061,308,032 | 3,061,308,274 | 248 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRRLRLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRRLRLLRLRR.lean) proves continuation given the entrance at move 3,061,308,274. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRRLRLLRLRR/highway`, `LRRRLRRRLRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRRLRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRRLRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRRLRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRRLRLLRLRR 248 -2 -2 3061308274
```
<!-- /claim-evidence -->
