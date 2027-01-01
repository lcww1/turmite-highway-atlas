# LLLLRLRRLRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRRLRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-64397fc7cf3b3a3d1928) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRRLRRRLLLL and one period](../../images/LLLLRLRRLRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 33,832,244,546 | 33,832,244,547 | 33,832,244,551 | 162 | (-1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRRLRRRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRRLRRRLLLL.lean) proves continuation given the entrance at move 33,832,244,551. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRLRRRLLLL/highway`, `LLLLRLRRLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRLRRRLLLL 162 -1 1 33832244551
```
<!-- /claim-evidence -->
