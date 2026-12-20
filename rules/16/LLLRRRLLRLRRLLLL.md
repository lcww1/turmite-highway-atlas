# LLLRRRLLRLRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRLRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-5917489dab3bf96a6008) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLLRLRRLLLL and one period](../../images/LLLRRRLLRLRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 278,285,197 | 278,285,198 | 278,285,198 | 312 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLLRLRRLLLL.lean) proves continuation given the entrance at move 278,285,198. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRLRRLLLL/highway`, `LLLRRRLLRLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRLRRLLLL 312 2 2 278285198
```
<!-- /claim-evidence -->
