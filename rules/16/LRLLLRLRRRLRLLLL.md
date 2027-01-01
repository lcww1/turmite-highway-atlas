# LRLLLRLRRRLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRRRLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/95fb1d09e6508bac03f1.html#t-26cd34a971f2c0e7f709) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRLRRRLRLLLL and one period](../../images/LRLLLRLRRRLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 81,817,714,871 | 81,817,714,872 | 81,817,714,872 | 280 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRLRRRLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRLRRRLRLLLL.lean) proves continuation given the entrance at move 81,817,714,872. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRRRLRLLLL/highway`, `LRLLLRLRRRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRRRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRRRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRRRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRRRLRLLLL 280 2 2 81817714872
```
<!-- /claim-evidence -->
