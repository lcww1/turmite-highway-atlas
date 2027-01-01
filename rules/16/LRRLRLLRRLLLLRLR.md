# LRRLRLLRRLLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRLLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/be4fa209921a4bcfd017.html#t-cfddbaaf2fe26121b825) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRLLLLRLR and one period](../../images/LRRLRLLRRLLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 23,537,862,277 | 23,537,862,278 | 23,537,862,942 | 696 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLLRRLLLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRLLLLRLR.lean) proves continuation given the entrance at move 23,537,862,942. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRLLLLRLR/highway`, `LRRLRLLRRLLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRLLLLRLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRLLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRLLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRLLLLRLR 696 4 -4 23537862942
```
<!-- /claim-evidence -->
