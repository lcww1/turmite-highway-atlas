# LLRLRLLRRRLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRRLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c11e27360610fda174f1.html#t-af830e0eb2314fd23cf5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRRLLLRRL and one period](../../images/LLRLRLLRRRLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 826,254,961 | 826,254,962 | 826,255,181 | 252 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRRLLLRRL.lean) proves continuation given the entrance at move 826,255,181. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRRLLLRRL/highway`, `LLRLRLLRRRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRRLLLRRL 252 -2 2 826255181
```
<!-- /claim-evidence -->
