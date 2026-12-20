# LLRRRLRRRRLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRRRLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-4dbe8f03d3eccaafd9b6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRRRLRRLLL and one period](../../images/LLRRRLRRRRLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 872,935,740 | 872,935,741 | 872,935,905 | 228 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRRRLRRLLL.lean) proves continuation given the entrance at move 872,935,905. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRRRLRRLLL/highway`, `LLRRRLRRRRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRRRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRRRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRRRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRRRLRRLLL 228 2 -2 872935905
```
<!-- /claim-evidence -->
