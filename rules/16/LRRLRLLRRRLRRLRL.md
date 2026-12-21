# LRRLRLLRRRLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRRLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/021a2e77966d6fe51c96.html#t-65b3b7eac514ee3b4e35) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRRLRRLRL and one period](../../images/LRRLRLLRRRLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,831,520,206 | 1,831,520,207 | 1,831,520,215 | 248 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLLRRRLRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRRLRRLRL.lean) proves continuation given the entrance at move 1,831,520,215. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRRLRRLRL/highway`, `LRRLRLLRRRLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRRLRRLRL` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRRLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRRLRRLRL 248 -2 -2 1831520215
```
<!-- /claim-evidence -->
