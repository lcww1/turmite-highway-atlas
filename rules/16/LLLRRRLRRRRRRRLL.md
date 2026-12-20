# LLLRRRLRRRRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRRRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-5012717f9045ff4ff236) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRRRRRRRLL and one period](../../images/LLLRRRLRRRRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 136,737,135 | 136,737,136 | 136,737,182 | 268 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRRRRRRRLL.lean) proves continuation given the entrance at move 136,737,182. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRRRRRRLL/highway`, `LLLRRRLRRRRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRRRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRRRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRRRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRRRRRRLL 268 -2 -2 136737182
```
<!-- /claim-evidence -->
