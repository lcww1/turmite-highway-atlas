# LLLRLLLLLRLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLLRLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d0a959ea968e6001e0d8.html#t-49dc6e29d5908aea9429) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLLRLRRLRL and one period](../../images/LLLRLLLLLRLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 17,450,489,867 | 17,450,489,868 | 17,450,489,870 | 468 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLLLLRLRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLLRLRRLRL.lean) proves continuation given the entrance at move 17,450,489,870. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLLRLRRLRL/highway`, `LLLRLLLLLRLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLLRLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLLRLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLLRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLLRLRRLRL 468 -2 2 17450489870
```
<!-- /claim-evidence -->
