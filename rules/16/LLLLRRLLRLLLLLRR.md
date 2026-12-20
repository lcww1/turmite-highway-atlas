# LLLLRRLLRLLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLLRLLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3d06225d3952e606767f.html#t-0cbd9984d13acd23d91d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLLRLLLLLRR and one period](../../images/LLLLRRLLRLLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 304,383,309 | 304,383,310 | 304,383,446 | 704 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLLRLLLLLRR.lean) proves continuation given the entrance at move 304,383,446. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLRLLLLLRR/highway`, `LLLLRRLLRLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLRLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLRLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLRLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLRLLLLLRR 704 4 -4 304383446
```
<!-- /claim-evidence -->
