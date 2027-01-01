# LRLRLLRLRLLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLRLRLLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/321767c6faa21aac72ef.html#t-75232673f80723ee9908) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLRLRLLLRLRL and one period](../../images/LRLRLLRLRLLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 13,371,965,916 | 13,371,965,917 | 13,371,965,920 | 400 | (+4, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLRLRLLLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLRLRLLLRLRL.lean) proves continuation given the entrance at move 13,371,965,920. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLRLRLLLRLRL/highway`, `LRLRLLRLRLLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLRLRLLLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLLRLRLLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLRLRLLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLRLRLLLRLRL 400 4 0 13371965920
```
<!-- /claim-evidence -->
