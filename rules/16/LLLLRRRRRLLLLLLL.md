# LLLLRRRRRLLLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRRRLLLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-11e0b9163d33d19197c1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRRRLLLLLLL and one period](../../images/LLLLRRRRRLLLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 224,496,399 | 224,496,400 | 224,496,560 | 300 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRRRLLLLLLL.lean) proves continuation given the entrance at move 224,496,560. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRRLLLLLLL/highway`, `LLLLRRRRRLLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRRLLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRRLLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRRLLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRRLLLLLLL 300 2 -2 224496560
```
<!-- /claim-evidence -->
