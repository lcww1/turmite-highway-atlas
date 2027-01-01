# LLLRLRRLLLLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLLLLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b12b6be8ff0a1312b3ec.html#t-e22600c5da8dddd8595b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLLLLLRRRR and one period](../../images/LLLRLRRLLLLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 77,426,908,170 | 77,426,908,171 | 77,426,908,171 | 332 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRLLLLLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLLLLLRRRR.lean) proves continuation given the entrance at move 77,426,908,171. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLLLLLRRRR/highway`, `LLLRLRRLLLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLLLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLLLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLLLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLLLLLRRRR 332 2 2 77426908171
```
<!-- /claim-evidence -->
