# LLLLRRLRRLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRRLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3f5a5219d86d703e2752.html#t-0fa9dde9d5b44d47f172) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLRRLLRLLLL and one period](../../images/LLLLRRLRRLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 612,038,746 | 612,038,747 | 612,038,749 | 236 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLRRLLRLLLL.lean) proves continuation given the entrance at move 612,038,749. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRRLLRLLLL/highway`, `LLLLRRLRRLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRRLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRRLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRRLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRRLLRLLLL 236 -2 2 612038749
```
<!-- /claim-evidence -->
