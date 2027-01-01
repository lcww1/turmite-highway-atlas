# LLRRRLRRLLRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/731c87708124e69acfab.html#t-f85cfcdf05b96cb00192) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRLLRRLLLR and one period](../../images/LLRRRLRRLLRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 39,488,686,310 | 39,488,686,311 | 39,488,686,324 | 212 | (+2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRRLLRRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLLRRLLLR.lean) proves continuation given the entrance at move 39,488,686,324. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLRRLLLR/highway`, `LLRRRLRRLLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLRRLLLR 212 2 0 39488686324
```
<!-- /claim-evidence -->
