# LLLLRLRLLLRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLLLRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-9c027401a12f3f0e4fb7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRLLLRLLRLL and one period](../../images/LLLLRLRLLLRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 710,292,462 | 710,292,463 | 710,292,605 | 150 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRLLLRLLRLL.lean) proves continuation given the entrance at move 710,292,605. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLLLRLLRLL/highway`, `LLLLRLRLLLRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLLLRLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLLLRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLLLRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLLLRLLRLL 150 1 1 710292605
```
<!-- /claim-evidence -->
