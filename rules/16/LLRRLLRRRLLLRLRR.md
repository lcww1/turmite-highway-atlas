# LLRRLLRRRLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRRLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-71d774e992fd1873c264) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRRRLLLRLRR and one period](../../images/LLRRLLRRRLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 720,738,272 | 720,738,273 | 720,738,273 | 70 | (+1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRRRLLLRLRR.lean) proves continuation given the entrance at move 720,738,273. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRRLLLRLRR/highway`, `LLRRLLRRRLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRRLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRRLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRRLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRRLLLRLRR 70 1 -1 720738273
```
<!-- /claim-evidence -->
