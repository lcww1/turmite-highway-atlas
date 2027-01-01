# LLLRLLRLRLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8d85896607120c747157.html#t-b317abcb244ba2941b59) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRLLRLLLL and one period](../../images/LLLRLLRLRLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 10,541,040,504 | 10,541,040,505 | 10,541,040,505 | 2,904 | (-12, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLRLLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRLLRLLLL.lean) proves continuation given the entrance at move 10,541,040,505. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLLRLLLL/highway`, `LLLRLLRLRLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLLRLLLL 2904 -12 -6 10541040505
```
<!-- /claim-evidence -->
