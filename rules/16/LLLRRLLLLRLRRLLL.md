# LLLRRLLLLRLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLLLRLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b8c007fd3b021555cdbc.html#t-ecb7ebf4cd19e76f7122) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLLLRLRRLLL and one period](../../images/LLLRRLLLLRLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 10,131,890,850 | 10,131,890,851 | 10,131,890,851 | 1,336 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLLLLRLRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLLLRLRRLLL.lean) proves continuation given the entrance at move 10,131,890,851. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLLLRLRRLLL/highway`, `LLLRRLLLLRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLLLRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRLLLLRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLLLRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLLLRLRRLLL 1336 -4 -4 10131890851
```
<!-- /claim-evidence -->
