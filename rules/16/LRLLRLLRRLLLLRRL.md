# LRLLRLLRRLLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLRRLLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cbd39bb38ce35e3e7c9f.html#t-f523f26aca37c46f75e0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLRRLLLLRRL and one period](../../images/LRLLRLLRRLLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 658,409,344 | 658,409,345 | 658,409,365 | 236 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLRRLLLLRRL.lean) proves continuation given the entrance at move 658,409,365. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLRRLLLLRRL/highway`, `LRLLRLLRRLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLRRLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRLLRRLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLRRLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLRRLLLLRRL 236 -2 -2 658409365
```
<!-- /claim-evidence -->
