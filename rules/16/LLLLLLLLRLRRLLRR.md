# LLLLLLLLRLRRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLRLRRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/312dcebe0ae24fffd9ae.html#t-b1e3a2237757afd74cbf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLRLRRLLRR and one period](../../images/LLLLLLLLRLRRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 124,843,420 | 124,843,421 | 124,843,744 | 476 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLRLRRLLRR.lean) proves continuation given the entrance at move 124,843,744. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLRLRRLLRR/highway`, `LLLLLLLLRLRRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLRLRRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLRLRRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLRLRRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLRLRRLLRR 476 -2 2 124843744
```
<!-- /claim-evidence -->
