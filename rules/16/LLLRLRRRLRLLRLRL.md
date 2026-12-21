# LLLRLRRRLRLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRLRLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7e02f819b4088c09764f.html#t-02a9bbf4c208239a5c29) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRRLRLLRLRL and one period](../../images/LLLRLRRRLRLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,400,848,066 | 1,400,848,067 | 1,400,848,159 | 192 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRRLRLLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRRLRLLRLRL.lean) proves continuation given the entrance at move 1,400,848,159. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRLRLLRLRL/highway`, `LLLRLRRRLRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRLRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRLRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRLRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRLRLLRLRL 192 2 2 1400848159
```
<!-- /claim-evidence -->
