# LLLLLRLLRRRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLRRRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-be49dad25201bc03616f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLRRRRRLRL and one period](../../images/LLLLLRLLRRRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 11,892,787,894 | 11,892,787,895 | 11,892,787,912 | 340 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLLRRRRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLRRRRRLRL.lean) proves continuation given the entrance at move 11,892,787,912. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLRRRRRLRL/highway`, `LLLLLRLLRRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLRRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLRRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLRRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLRRRRRLRL 340 2 -2 11892787912
```
<!-- /claim-evidence -->
