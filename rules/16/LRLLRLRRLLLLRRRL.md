# LRLLRLRRLLLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLLLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9ff9e5b13a73a8cd3c59.html#t-4d69e1ba58b51173ec5d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLLLLRRRL and one period](../../images/LRLLRLRRLLLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 221,748,840 | 221,748,841 | 221,748,844 | 512 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLLLLRRRL.lean) proves continuation given the entrance at move 221,748,844. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLLLLRRRL/highway`, `LRLLRLRRLLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLLLLRRRL 512 -4 -4 221748844
```
<!-- /claim-evidence -->
