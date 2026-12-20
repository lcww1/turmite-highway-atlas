# LLLRLLRRLRLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f0a4a8e74d93833d15a3.html#t-60b81663ca861c7c3959) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRLRLLLL and one period](../../images/LLLRLLRRLRLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 823,892,526 | 823,892,527 | 823,892,529 | 320 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRLRLLLL.lean) proves continuation given the entrance at move 823,892,529. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLRLLLL/highway`, `LLLRLLRRLRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLRLLLL 320 -2 -2 823892529
```
<!-- /claim-evidence -->
