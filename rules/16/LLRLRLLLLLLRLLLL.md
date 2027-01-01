# LLRLRLLLLLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLLLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e3d24c8a77158197ca9e.html#t-4de7a8040c9f80f0a220) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLLLLLRLLLL and one period](../../images/LLRLRLLLLLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 28,570,789,260 | 28,570,789,261 | 28,570,789,262 | 452 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLLLLLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLLLLLRLLLL.lean) proves continuation given the entrance at move 28,570,789,262. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLLLLRLLLL/highway`, `LLRLRLLLLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLLLLRLLLL 452 2 -2 28570789262
```
<!-- /claim-evidence -->
