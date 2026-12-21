# LLRLRLLRRLRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/da7a1d908891ee3e4d30.html#t-77058c597ba026334a09) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRLRRLLRL and one period](../../images/LLRLRLLRRLRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 9,370,261,746 | 9,370,261,747 | 9,370,261,747 | 272 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRRLRRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRLRRLLRL.lean) proves continuation given the entrance at move 9,370,261,747. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLRRLLRL/highway`, `LLRLRLLRRLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLRRLLRL 272 2 -2 9370261747
```
<!-- /claim-evidence -->
