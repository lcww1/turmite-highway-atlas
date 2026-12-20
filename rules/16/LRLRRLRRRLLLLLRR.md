# LRLRRLRRRLLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c14ac09352bd5de30676.html#t-5ca0202f8169f33d3b4c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRRLLLLLRR and one period](../../images/LRLRRLRRRLLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 421,841,152 | 421,841,153 | 421,841,372 | 258 | (-3, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRRLLLLLRR.lean) proves continuation given the entrance at move 421,841,372. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLLLLRR/highway`, `LRLRRLRRRLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLLLLRR 258 -3 1 421841372
```
<!-- /claim-evidence -->
