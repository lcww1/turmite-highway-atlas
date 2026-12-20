# LRLRRRLRRRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/48104f950bd79f82ad15.html#t-33f76e1fce703d122d7d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRRRLRLRRL and one period](../../images/LRLRRRLRRRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 362,456,572 | 362,456,573 | 362,456,635 | 338 | (-3, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRRRLRLRRL.lean) proves continuation given the entrance at move 362,456,635. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRRLRLRRL/highway`, `LRLRRRLRRRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRRLRLRRL 338 -3 1 362456635
```
<!-- /claim-evidence -->
