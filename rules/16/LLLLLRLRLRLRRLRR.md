# LLLLLRLRLRLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLRLRLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-4ffd879ae418c8077598) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLRLRLRRLRR and one period](../../images/LLLLLRLRLRLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 26,974,328,629 | 26,974,328,630 | 26,974,328,634 | 252 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLRLRLRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLRLRLRRLRR.lean) proves continuation given the entrance at move 26,974,328,634. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLRLRLRRLRR/highway`, `LLLLLRLRLRLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLRLRLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLRLRLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLRLRLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLRLRLRRLRR 252 2 -2 26974328634
```
<!-- /claim-evidence -->
