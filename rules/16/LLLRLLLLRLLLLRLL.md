# LLLRLLLLRLLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRLLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-769bd0981a651ded44d7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLRLLLLRLL and one period](../../images/LLLRLLLLRLLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 47,162,693,096 | 47,162,693,097 | 47,162,693,108 | 348 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLLLRLLLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLRLLLLRLL.lean) proves continuation given the entrance at move 47,162,693,108. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRLLLLRLL/highway`, `LLLRLLLLRLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRLLLLRLL 348 -2 -2 47162693108
```
<!-- /claim-evidence -->
