# LRLRLRLRRRRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3973a75348d52af72526.html#t-b87f516ed4e1dcd742da) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRRRLRRLL and one period](../../images/LRLRLRLRRRRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 23,818,103,263 | 23,818,103,264 | 23,818,103,270 | 228 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRRRRLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRRRLRRLL.lean) proves continuation given the entrance at move 23,818,103,270. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRRLRRLL/highway`, `LRLRLRLRRRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRRLRRLL 228 -2 -2 23818103270
```
<!-- /claim-evidence -->
