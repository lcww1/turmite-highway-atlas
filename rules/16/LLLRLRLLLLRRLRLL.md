# LLLRLRLLLLRRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRLLLLRRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c35b4dceb0ffd8154bc5.html#t-3b632d487e9a88d66b18) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRLLLLRRLRLL and one period](../../images/LLLRLRLLLLRRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 61,879,384,571 | 61,879,384,572 | 61,879,384,594 | 9,230 | (+25, -25) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRLLLLRRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRLLLLRRLRLL.lean) proves continuation given the entrance at move 61,879,384,594. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRLLLLRRLRLL/highway`, `LLLRLRLLLLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRLLLLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRLLLLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRLLLLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRLLLLRRLRLL 9230 25 -25 61879384594
```
<!-- /claim-evidence -->
