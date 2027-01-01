# LLRRRRRLRRRRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRRLRRRRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f5e05a5cca86295f3f8e.html#t-f156397364842bc38805) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRRLRRRRRRLR and one period](../../images/LLRRRRRLRRRRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 60,064,286,850 | 60,064,286,851 | 60,064,286,854 | 428 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRRLRRRRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRRLRRRRRRLR.lean) proves continuation given the entrance at move 60,064,286,854. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRRLRRRRRRLR/highway`, `LLRRRRRLRRRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRRLRRRRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRRRRRLRRRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRRLRRRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRRLRRRRRRLR 428 -2 -2 60064286854
```
<!-- /claim-evidence -->
