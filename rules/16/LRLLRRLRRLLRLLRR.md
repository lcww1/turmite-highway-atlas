# LRLLRRLRRLLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRLLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/aaa49f8ad983c4979084.html#t-a7303c292248b07469c8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRRLLRLLRR and one period](../../images/LRLLRRLRRLLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 60,909,242,491 | 60,909,242,492 | 60,909,242,492 | 1,000 | (-6, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRRLLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRRLLRLLRR.lean) proves continuation given the entrance at move 60,909,242,492. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRLLRLLRR/highway`, `LRLLRRLRRLLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRLLRLLRR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRLLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRLLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRLLRLLRR 1000 -6 -2 60909242492
```
<!-- /claim-evidence -->
