# LLRLRLLRLRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/461c317cf1fb956acc54.html#t-5c57f1d98fa63cf5534b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLRLRLRRL and one period](../../images/LLRLRLLRLRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 49,172,204,701 | 49,172,204,702 | 49,172,204,702 | 208 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRLRLRLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLRLRLRRL.lean) proves continuation given the entrance at move 49,172,204,702. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRLRLRRL/highway`, `LLRLRLLRLRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRLRLRRL 208 2 -2 49172204702
```
<!-- /claim-evidence -->
