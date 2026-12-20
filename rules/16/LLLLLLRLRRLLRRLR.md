# LLLLLLRLRRLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLRRLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-aaccdbed24b6a5ec6070) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRLRRLLRRLR and one period](../../images/LLLLLLRLRRLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 728,604,121 | 728,604,122 | 728,604,498 | 380 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRLRRLLRRLR.lean) proves continuation given the entrance at move 728,604,498. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLRRLLRRLR/highway`, `LLLLLLRLRRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLRRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLRRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLRRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLRRLLRRLR 380 2 -2 728604498
```
<!-- /claim-evidence -->
