# LLLLLLLRLRRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRLRRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/994738c87b383fce94ca.html#t-8409ade91945576e0163) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRLRRLLLRR and one period](../../images/LLLLLLLRLRRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 492,027,405 | 492,027,406 | 492,027,522 | 380 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRLRRLLLRR.lean) proves continuation given the entrance at move 492,027,522. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRLRRLLLRR/highway`, `LLLLLLLRLRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRLRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRLRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRLRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRLRRLLLRR 380 2 -2 492027522
```
<!-- /claim-evidence -->
