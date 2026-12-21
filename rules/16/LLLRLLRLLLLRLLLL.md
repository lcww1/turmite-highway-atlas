# LLLRLLRLLLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8da8a6bc361b6a7dddbc.html#t-af6a8d8f8363e660f6a2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLLLRLLLL and one period](../../images/LLLRLLRLLLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,166,262,896 | 6,166,262,897 | 6,166,262,897 | 340 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLLLLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLLLRLLLL.lean) proves continuation given the entrance at move 6,166,262,897. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLLRLLLL/highway`, `LLLRLLRLLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLLRLLLL 340 -2 -2 6166262897
```
<!-- /claim-evidence -->
