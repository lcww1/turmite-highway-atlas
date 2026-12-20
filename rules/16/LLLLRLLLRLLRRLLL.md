# LLLLRLLLRLLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRLLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5dcf704e732954e50bf6.html#t-27698a3534779c32ec7b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRLLRRLLL and one period](../../images/LLLLRLLLRLLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 923,164,110 | 923,164,111 | 923,164,167 | 2,144 | (+8, +8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRLLRRLLL.lean) proves continuation given the entrance at move 923,164,167. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRLLRRLLL/highway`, `LLLLRLLLRLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRLLRRLLL 2144 8 8 923164167
```
<!-- /claim-evidence -->
