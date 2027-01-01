# LLLRRLLRRRRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLRRRRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-a0017a79dd49766fddbc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLRRRRLLLLR and one period](../../images/LLLRRLLRRRRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 37,442,259,530 | 37,442,259,531 | 37,442,259,557 | 142 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLLRRRRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLRRRRLLLLR.lean) proves continuation given the entrance at move 37,442,259,557. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLRRRRLLLLR/highway`, `LLLRRLLRRRRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLRRRRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRLLRRRRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLRRRRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLRRRRLLLLR 142 -1 -1 37442259557
```
<!-- /claim-evidence -->
