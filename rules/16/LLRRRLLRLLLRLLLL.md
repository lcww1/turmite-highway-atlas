# LLRRRLLRLLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b61b731e90723e6bbbc1.html#t-9677462030d4a33becfb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLLLRLLLL and one period](../../images/LLRRRLLRLLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,184,696,594 | 1,184,696,595 | 1,184,696,827 | 380 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLRLLLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLLLRLLLL.lean) proves continuation given the entrance at move 1,184,696,827. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLRLLLL/highway`, `LLRRRLLRLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLRLLLL 380 2 2 1184696827
```
<!-- /claim-evidence -->
