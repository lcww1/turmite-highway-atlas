# LLLLLRLLLLRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLLRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/81ed83fb2c1d6e5fe416.html#t-05245623ee37409e32b8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLLLRLRLRL and one period](../../images/LLLLLRLLLLRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,533,076,631 | 4,533,076,632 | 4,533,076,635 | 392 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLLLLRLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLLLRLRLRL.lean) proves continuation given the entrance at move 4,533,076,635. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLLRLRLRL/highway`, `LLLLLRLLLLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLLRLRLRL 392 2 2 4533076635
```
<!-- /claim-evidence -->
