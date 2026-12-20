# LRLLRRRLRRLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRRLRRLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/602d6f9644d39fb09fd4.html#t-990fe2558beab1783c29) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRRLRRLLLLLR and one period](../../images/LRLLRRRLRRLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 135,846,318 | 135,846,319 | 135,847,586 | 1,308 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRRLRRLLLLLR.lean) proves continuation given the entrance at move 135,847,586. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRRLRRLLLLLR/highway`, `LRLLRRRLRRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRRLRRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRRRLRRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRRLRRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRRLRRLLLLLR 1308 -6 6 135847586
```
<!-- /claim-evidence -->
