# LLRRRRRLRRLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRRRLRRLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f9c0fa226c390b133f12.html#t-3ff9ad99b94ed7d6b075) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRRRLRRLLRRLL and one period](../../images/LLRRRRRLRRLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,212,673,173 | 5,212,673,174 | 5,212,673,390 | 268 | (+0, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRRRLRRLLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRRRLRRLLRRLL.lean) proves continuation given the entrance at move 5,212,673,390. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRRRLRRLLRRLL/highway`, `LLRRRRRLRRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRRRLRRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRRRLRRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRRRLRRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRRRLRRLLRRLL 268 0 -2 5212673390
```
<!-- /claim-evidence -->
