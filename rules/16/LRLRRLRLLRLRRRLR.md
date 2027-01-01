# LRLRRLRLLRLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLLRLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b51078bb98a40fe8ab8b.html#t-0118c1eb4237dcce07f4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRLLRLRRRLR and one period](../../images/LRLRRLRLLRLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 28,623,695,716 | 28,623,695,717 | 28,623,696,368 | 704 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLRLLRLRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLLRLRRRLR.lean) proves continuation given the entrance at move 28,623,696,368. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLLRLRRRLR/highway`, `LRLRRLRLLRLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLLRLRRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLLRLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLLRLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLLRLRRRLR 704 4 4 28623696368
```
<!-- /claim-evidence -->
