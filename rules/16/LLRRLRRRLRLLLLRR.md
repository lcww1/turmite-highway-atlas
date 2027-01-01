# LLRRLRRRLRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/22ee4fc7782500ca773c.html#t-85beb325471ad2641509) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRRLRLLLLRR and one period](../../images/LLRRLRRRLRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 35,694,359,351 | 35,694,359,352 | 35,694,359,352 | 212 | (-2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRRLRLLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRRLRLLLLRR.lean) proves continuation given the entrance at move 35,694,359,352. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLRLLLLRR/highway`, `LLRRLRRRLRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLRLLLLRR 212 -2 0 35694359352
```
<!-- /claim-evidence -->
