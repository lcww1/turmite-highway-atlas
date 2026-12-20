# LLRRLLLLLRLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLLLRLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-0a8375b54da8342ce4c5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLLLRLRRLRR and one period](../../images/LLRRLLLLLRLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 128,706,469 | 128,706,470 | 128,706,596 | 130 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLLLRLRRLRR.lean) proves continuation given the entrance at move 128,706,596. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLLLRLRRLRR/highway`, `LLRRLLLLLRLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLLLRLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLLLLLRLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLLLRLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLLLRLRRLRR 130 1 1 128706596
```
<!-- /claim-evidence -->
