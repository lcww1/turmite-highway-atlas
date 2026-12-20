# LLRRLLLLLRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLLLRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/29ce24347cbae801be49.html#t-8af3d0ed16ae58a021b3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLLLRLLLLRR and one period](../../images/LLRRLLLLLRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 124,205,364 | 124,205,365 | 124,205,371 | 1,916 | (-8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLLLRLLLLRR.lean) proves continuation given the entrance at move 124,205,371. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLLLRLLLLRR/highway`, `LLRRLLLLLRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLLLRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLLLLLRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLLLRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLLLRLLLLRR 1916 -8 -8 124205371
```
<!-- /claim-evidence -->
