# LRLLRRRLRLLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRRLRLLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ed14d90aca132f0c62fb.html#t-755984e758634c05b52e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRRLRLLRLRRL and one period](../../images/LRLLRRRLRLLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 509,692,978 | 509,692,979 | 509,692,979 | 664 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRRLRLLRLRRL.lean) proves continuation given the entrance at move 509,692,979. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRRLRLLRLRRL/highway`, `LRLLRRRLRLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRRLRLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRRLRLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRRLRLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRRLRLLRLRRL 664 -4 4 509692979
```
<!-- /claim-evidence -->
