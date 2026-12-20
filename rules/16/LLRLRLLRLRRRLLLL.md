# LLRLRLLRLRRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0191c603a84b091da885.html#t-88119825252a5210b0a4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLRRRLLLL and one period](../../images/LLRLRLLRLRRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 449,776,566 | 449,776,567 | 449,776,583 | 244 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLRRRLLLL.lean) proves continuation given the entrance at move 449,776,583. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRRRLLLL/highway`, `LLRLRLLRLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRRRLLLL 244 -2 -2 449776583
```
<!-- /claim-evidence -->
