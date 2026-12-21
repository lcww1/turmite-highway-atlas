# LLLLLLLRLRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRLRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-23a63fa74d4b1ac4d6f3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRLRLRLLRR and one period](../../images/LLLLLLLRLRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,640,375,117 | 1,640,375,118 | 1,640,375,291 | 198 | (+1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLRLRLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRLRLRLLRR.lean) proves continuation given the entrance at move 1,640,375,291. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRLRLRLLRR/highway`, `LLLLLLLRLRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRLRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRLRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRLRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRLRLRLLRR 198 1 -1 1640375291
```
<!-- /claim-evidence -->
