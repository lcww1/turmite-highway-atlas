# LLLLLLLLLLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLLLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-2945137a88f6456fec20) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLLLLLLRLRR and one period](../../images/LLLLLLLLLLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 375,686,964 | 375,686,965 | 375,687,620 | 872 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLLLLLLRLRR.lean) proves continuation given the entrance at move 375,687,620. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLLLLRLRR/highway`, `LLLLLLLLLLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLLLLRLRR 872 -2 2 375687620
```
<!-- /claim-evidence -->
