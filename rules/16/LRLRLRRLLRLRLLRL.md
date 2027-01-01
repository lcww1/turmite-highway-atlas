# LRLRLRRLLRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/668f1fbc2d83c81042ee.html#t-de3bc5d990c8b340f1c7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLLRLRLLRL and one period](../../images/LRLRLRRLLRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 43,430,052,882 | 43,430,052,883 | 43,430,052,883 | 278 | (-1, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRLLRLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLLRLRLLRL.lean) proves continuation given the entrance at move 43,430,052,883. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRLRLLRL/highway`, `LRLRLRRLLRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRLRLLRL 278 -1 -3 43430052883
```
<!-- /claim-evidence -->
