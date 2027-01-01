# LRLRLRLRRRRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3973a75348d52af72526.html#t-b87f516ed4e1dcd742da) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRRRLRRRR and one period](../../images/LRLRLRLRRRRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 74,147,288,055 | 74,147,288,056 | 74,147,288,056 | 228 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRRRRLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRRRLRRRR.lean) proves continuation given the entrance at move 74,147,288,056. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRRLRRRR/highway`, `LRLRLRLRRRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRRLRRRR 228 -2 -2 74147288056
```
<!-- /claim-evidence -->
