# LRLLRLLLLLLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLLLLLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/abd6872b96101949c0d1.html#t-2223cf1f4e02e5e25d8c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLLLLLLLLRL and one period](../../images/LRLLRLLLLLLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,971,975,310 | 3,971,975,311 | 3,971,975,545 | 1,476 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLLLLLLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLLLLLLLLRL.lean) proves continuation given the entrance at move 3,971,975,545. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLLLLLLLLRL/highway`, `LRLLRLLLLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLLLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRLLLLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLLLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLLLLLLLLRL 1476 -6 -6 3971975545
```
<!-- /claim-evidence -->
