# LLLLLLRLLRRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLLRRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-1e90ac7744a702e780f7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRLLRRLLLRR and one period](../../images/LLLLLLRLLRRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 332,354,367 | 332,354,368 | 332,354,602 | 484 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRLLRRLLLRR.lean) proves continuation given the entrance at move 332,354,602. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLLRRLLLRR/highway`, `LLLLLLRLLRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLLRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLLRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLLRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLLRRLLLRR 484 2 -2 332354602
```
<!-- /claim-evidence -->
