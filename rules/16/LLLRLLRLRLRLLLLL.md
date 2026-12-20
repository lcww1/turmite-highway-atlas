# LLLRLLRLRLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/81ed83fb2c1d6e5fe416.html#t-3b6c0157dbb10fe5a5ea) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRLRLLLLL and one period](../../images/LLLRLLRLRLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 427,338,720 | 427,338,721 | 427,338,726 | 288 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRLRLLLLL.lean) proves continuation given the entrance at move 427,338,726. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLRLLLLL/highway`, `LLLRLLRLRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLRLLLLL 288 2 -2 427338726
```
<!-- /claim-evidence -->
