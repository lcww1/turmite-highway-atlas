# LLLRRRRRLLLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRRRLLLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-96282b558df1cf707949) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRRRLLLRLLLR and one period](../../images/LLLRRRRRLLLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 18,202,183,754 | 18,202,183,755 | 18,202,183,755 | 992 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRRRLLLRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRRRLLLRLLLR.lean) proves continuation given the entrance at move 18,202,183,755. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRRRLLLRLLLR/highway`, `LLLRRRRRLLLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRRRLLLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRRRRLLLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRRRLLLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRRRLLLRLLLR 992 -6 -6 18202183755
```
<!-- /claim-evidence -->
