# LLLLLLLLRLLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLRLLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-0f4e961c60ec1ef22c87) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLRLLRLRRR and one period](../../images/LLLLLLLLRLLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 686,326,309 | 686,326,310 | 686,326,490 | 388 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLRLLRLRRR.lean) proves continuation given the entrance at move 686,326,490. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLRLLRLRRR/highway`, `LLLLLLLLRLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLRLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLRLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLRLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLRLLRLRRR 388 -2 2 686326490
```
<!-- /claim-evidence -->
