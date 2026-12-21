# LLLRLRRLRLLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f5e05a5cca86295f3f8e.html#t-2ff9f5dbddaba7cb6e8f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLRLLRRLLL and one period](../../images/LLLRLRRLRLLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,399,698,282 | 1,399,698,283 | 1,399,698,284 | 304 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRLRLLRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLRLLRRLLL.lean) proves continuation given the entrance at move 1,399,698,284. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLLRRLLL/highway`, `LLLRLRRLRLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLLRRLLL 304 2 -2 1399698284
```
<!-- /claim-evidence -->
