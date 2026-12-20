# LLRRLLLLRRRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLLRRRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-87781eb8eec2718dd2e3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLLRRRLLLLL and one period](../../images/LLRRLLLLRRRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 755,030,123 | 755,030,124 | 755,030,127 | 264 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLLRRRLLLLL.lean) proves continuation given the entrance at move 755,030,127. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLLRRRLLLLL/highway`, `LLRRLLLLRRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLLRRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLLRRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLLRRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLLRRRLLLLL 264 -2 -2 755030127
```
<!-- /claim-evidence -->
