# LRRRRRRLRRRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRRRLRRRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c8c0c33c91d017a790f7.html#t-4324bff72d7ee1cd1a5e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRRRRLRRRRRLRR and one period](../../images/LRRRRRRLRRRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 28,892,511,133 | 28,892,511,134 | 28,892,511,134 | 1,824 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRRRRLRRRRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRRRRLRRRRRLRR.lean) proves continuation given the entrance at move 28,892,511,134. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRRRLRRRRRLRR/highway`, `LRRRRRRLRRRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRRRLRRRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRRRRRRLRRRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRRRLRRRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRRRLRRRRRLRR 1824 -6 6 28892511134
```
<!-- /claim-evidence -->
