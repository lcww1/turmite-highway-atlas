# LLLLRLRRLRLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRRLRLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-4acac2ef28423c8e3a88) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRRLRLRLRRR and one period](../../images/LLLLRLRRLRLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 65,262,939,952 | 65,262,939,953 | 65,262,939,989 | 288 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRRLRLRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRRLRLRLRRR.lean) proves continuation given the entrance at move 65,262,939,989. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRLRLRLRRR/highway`, `LLLLRLRRLRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRLRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRLRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRLRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRLRLRLRRR 288 -2 -2 65262939989
```
<!-- /claim-evidence -->
