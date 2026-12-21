# LLRLRLLRLRLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/069140b77b7ae6e939f6.html#t-dd9d8587fcc05fe6c522) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLRLLRRRR and one period](../../images/LLRLRLLRLRLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,055,417,028 | 4,055,417,029 | 4,055,417,033 | 260 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRLRLLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLRLLRRRR.lean) proves continuation given the entrance at move 4,055,417,033. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRLLRRRR/highway`, `LLRLRLLRLRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRLLRRRR 260 2 -2 4055417033
```
<!-- /claim-evidence -->
