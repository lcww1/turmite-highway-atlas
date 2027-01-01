# LRRLRRLLLLLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRLLLLLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f54658de6521e69656c7.html#t-43970fc595a1a0e59821) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRRLLLLLRLRRL and one period](../../images/LRRLRRLLLLLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 56,656,922,288 | 56,656,922,289 | 56,656,922,289 | 19,292 | (+44, +44) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRRLLLLLRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRRLLLLLRLRRL.lean) proves continuation given the entrance at move 56,656,922,289. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRLLLLLRLRRL/highway`, `LRRLRRLLLLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRLLLLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRRLRRLLLLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRLLLLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRLLLLLRLRRL 19292 44 44 56656922289
```
<!-- /claim-evidence -->
