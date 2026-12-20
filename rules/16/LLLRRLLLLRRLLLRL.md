# LLLRRLLLLRRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLLLRRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-d04408a11e4d1b0faad8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLLLLRRLLLRL and one period](../../images/LLLRRLLLLRRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 607,026,168 | 607,026,169 | 607,026,173 | 408 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLLLRRLLLRL.lean) proves continuation given the entrance at move 607,026,173. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLLLRRLLLRL/highway`, `LLLRRLLLLRRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLLLRRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLLLLRRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLLLRRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLLLRRLLLRL 408 -2 -2 607026173
```
<!-- /claim-evidence -->
