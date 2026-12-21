# LLRRRLRLLLLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLLLLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ea8722f0ede9ff9664c5.html#t-1382da07e98e1d7c05d9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRLLLLLRLRL and one period](../../images/LLRRRLRLLLLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,273,166,622 | 3,273,166,623 | 3,273,167,010 | 392 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRLLLLLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRLLLLLRLRL.lean) proves continuation given the entrance at move 3,273,167,010. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLLLLLRLRL/highway`, `LLRRRLRLLLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLLLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLLLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLLLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLLLLLRLRL 392 -2 2 3273167010
```
<!-- /claim-evidence -->
