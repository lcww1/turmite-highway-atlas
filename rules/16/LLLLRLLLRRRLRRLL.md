# LLLLRLLLRRRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRRRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5759804559fd55a1bb22.html#t-8c0aeb4ea8d44e6264c0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRRRLRRLL and one period](../../images/LLLLRLLLRRRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 134,149,120 | 134,149,121 | 134,149,241 | 240 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRRRLRRLL.lean) proves continuation given the entrance at move 134,149,241. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRRRLRRLL/highway`, `LLLLRLLLRRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRRRLRRLL 240 -2 -2 134149241
```
<!-- /claim-evidence -->
