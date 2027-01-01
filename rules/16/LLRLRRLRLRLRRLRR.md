# LLRLRRLRLRLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fefcd60995448b7a1d2a.html#t-ac35886db64bfdcecffa) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRLRRLRR and one period](../../images/LLRLRRLRLRLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 53,640,404,942 | 53,640,404,943 | 53,640,404,943 | 272 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLRLRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRLRRLRR.lean) proves continuation given the entrance at move 53,640,404,943. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRLRRLRR/highway`, `LLRLRRLRLRLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRLRRLRR 272 2 2 53640404943
```
<!-- /claim-evidence -->
