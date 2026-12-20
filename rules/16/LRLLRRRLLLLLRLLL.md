# LRLLRRRLLLLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRRLLLLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f20ee111c33c1edce387.html#t-4d6bf0739a905056027d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRRLLLLLRLLL and one period](../../images/LRLLRRRLLLLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 509,516,375 | 509,516,376 | 509,516,377 | 1,756 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRRLLLLLRLLL.lean) proves continuation given the entrance at move 509,516,377. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRRLLLLLRLLL/highway`, `LRLLRRRLLLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRRLLLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRRLLLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRRLLLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRRLLLLLRLLL 1756 8 -8 509516377
```
<!-- /claim-evidence -->
