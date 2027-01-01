# LLLRLLLLRRLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRRLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3d4265b9762f479e11b4.html#t-eb66f804dc19ad0b70f9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLRRLLLRLL and one period](../../images/LLLRLLLLRRLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 72,209,957,461 | 72,209,957,462 | 72,209,957,462 | 540 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLLLRRLLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLRRLLLRLL.lean) proves continuation given the entrance at move 72,209,957,462. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRRLLLRLL/highway`, `LLLRLLLLRRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRRLLLRLL 540 -2 -2 72209957462
```
<!-- /claim-evidence -->
