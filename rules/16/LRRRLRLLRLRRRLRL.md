# LRRRLRLLRLRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRLLRLRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/00c77759c47f77af9bb6.html#t-c1bd137738d5fab23880) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRLLRLRRRLRL and one period](../../images/LRRRLRLLRLRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 51,705,909,168 | 51,705,909,169 | 51,705,909,171 | 464 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRLLRLRRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRLLRLRRRLRL.lean) proves continuation given the entrance at move 51,705,909,171. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRLLRLRRRLRL/highway`, `LRRRLRLLRLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRLLRLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LRRRLRLLRLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRLLRLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRLLRLRRRLRL 464 -4 -4 51705909171
```
<!-- /claim-evidence -->
