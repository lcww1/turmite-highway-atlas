# LLLLRLLRLRLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRLRLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fd60688cf58e0363daf9.html#t-b750d67e1e6d0e6280b2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRLRLLRLLR and one period](../../images/LLLLRLLRLRLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 168,167,780 | 168,167,781 | 168,167,781 | 348 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRLRLLRLLR.lean) proves continuation given the entrance at move 168,167,781. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRLRLLRLLR/highway`, `LLLLRLLRLRLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRLRLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRLRLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRLRLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRLRLLRLLR 348 2 2 168167781
```
<!-- /claim-evidence -->
