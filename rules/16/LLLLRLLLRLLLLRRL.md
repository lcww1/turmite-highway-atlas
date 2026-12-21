# LLLLRLLLRLLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c48d02a36191f7dd5a59.html#t-12a92913967a160e081c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRLLLLRRL and one period](../../images/LLLLRLLLRLLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,880,790,459 | 3,880,790,460 | 3,880,790,472 | 1,204 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLLRLLLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRLLLLRRL.lean) proves continuation given the entrance at move 3,880,790,472. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLLLLRRL/highway`, `LLLLRLLLRLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLLLLRRL 1204 2 -2 3880790472
```
<!-- /claim-evidence -->
