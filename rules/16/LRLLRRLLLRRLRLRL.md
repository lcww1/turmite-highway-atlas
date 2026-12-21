# LRLLRRLLLRRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLLRRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c1bedf9c8742b7c49d57.html#t-3f0d5208834549a15eff) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLLRRLRLRL and one period](../../images/LRLLRRLLLRRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,309,455,089 | 6,309,455,090 | 6,309,455,090 | 292 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLLLRRLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLLRRLRLRL.lean) proves continuation given the entrance at move 6,309,455,090. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLLRRLRLRL/highway`, `LRLLRRLLLRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLLRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLLRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLLRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLLRRLRLRL 292 -2 -2 6309455090
```
<!-- /claim-evidence -->
