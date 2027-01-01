# LLLRLLRLRLLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/13636a23ef3eb5c142e7.html#t-37405c66d8acd084e034) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRLLLLLRL and one period](../../images/LLLRLLRLRLLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 68,718,926,944 | 68,718,926,945 | 68,718,927,221 | 280 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLRLLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRLLLLLRL.lean) proves continuation given the entrance at move 68,718,927,221. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLLLLLRL/highway`, `LLLRLLRLRLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLLLLLRL 280 2 2 68718927221
```
<!-- /claim-evidence -->
