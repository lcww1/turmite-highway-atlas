# LLLLRRLRLLLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLRLLLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-890c365f685a46122d30) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLRLLLRLRLL and one period](../../images/LLLLRRLRLLLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 176,639,575 | 176,639,576 | 176,639,857 | 356 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLRLLLRLRLL.lean) proves continuation given the entrance at move 176,639,857. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLRLLLRLRLL/highway`, `LLLLRRLRLLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLRLLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLRLLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLRLLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLRLLLRLRLL 356 -2 -2 176639857
```
<!-- /claim-evidence -->
