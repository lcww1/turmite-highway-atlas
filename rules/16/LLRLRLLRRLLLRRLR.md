# LLRLRLLRRLLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/069140b77b7ae6e939f6.html#t-acfee090da57f8041cb0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRLLLRRLR and one period](../../images/LLRLRLLRRLLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 164,939,170 | 164,939,171 | 164,939,171 | 304 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRLLLRRLR.lean) proves continuation given the entrance at move 164,939,171. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLRRLR/highway`, `LLRLRLLRRLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLRRLR 304 -2 2 164939171
```
<!-- /claim-evidence -->
