# LRLLRLRRRLRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRRLRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/27ceb63b2b75f2c26f48.html#t-4667bbe81f288afea88b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRRLRLRLRL and one period](../../images/LRLLRLRRRLRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 14,458,746,451 | 14,458,746,452 | 14,458,746,452 | 776 | (+2, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRRRLRLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRRLRLRLRL.lean) proves continuation given the entrance at move 14,458,746,452. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRRLRLRLRL/highway`, `LRLLRLRRRLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRRLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRRLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRRLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRRLRLRLRL 776 2 -6 14458746452
```
<!-- /claim-evidence -->
