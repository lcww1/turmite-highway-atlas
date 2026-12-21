# LLRRRLLRLLLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html#t-bdb626d299810ddaaee1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLLLRRRRR and one period](../../images/LLRRRLLRLLLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,693,244,652 | 2,693,244,653 | 2,693,244,658 | 240 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLRLLLRRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLLLRRRRR.lean) proves continuation given the entrance at move 2,693,244,658. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLRRRRR/highway`, `LLRRRLLRLLLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLRRRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLRRRRR 240 2 -2 2693244658
```
<!-- /claim-evidence -->
