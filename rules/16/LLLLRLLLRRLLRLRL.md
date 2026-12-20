# LLLLRLLLRRLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRRLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9adeca99dbc92b95488b.html#t-cbb96e9b2ab6824b0553) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRRLLRLRL and one period](../../images/LLLLRLLLRRLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 150,395,386 | 150,395,387 | 150,395,387 | 256 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRRLLRLRL.lean) proves continuation given the entrance at move 150,395,387. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRRLLRLRL/highway`, `LLLLRLLLRRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRRLLRLRL 256 -2 -2 150395387
```
<!-- /claim-evidence -->
