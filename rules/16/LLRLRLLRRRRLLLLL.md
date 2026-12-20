# LLRLRLLRRRRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRRRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/34391728d3e7d33f192e.html#t-0f0881d9e8610742c9c9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRRRLLLLL and one period](../../images/LLRLRLLRRRRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 216,399,000 | 216,399,001 | 216,399,003 | 1,620 | (+6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRRRLLLLL.lean) proves continuation given the entrance at move 216,399,003. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRRRLLLLL/highway`, `LLRLRLLRRRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRRRLLLLL 1620 6 6 216399003
```
<!-- /claim-evidence -->
