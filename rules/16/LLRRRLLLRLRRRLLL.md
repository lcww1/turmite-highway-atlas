# LLRRRLLLRLRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRLRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-a7cd2f1cc25337940fff) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLRLRRRLLL and one period](../../images/LLRRRLLLRLRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 247,475,138 | 247,475,139 | 247,475,139 | 800 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLRLRRRLLL.lean) proves continuation given the entrance at move 247,475,139. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRLRRRLLL/highway`, `LLRRRLLLRLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRLRRRLLL 800 -4 -4 247475139
```
<!-- /claim-evidence -->
