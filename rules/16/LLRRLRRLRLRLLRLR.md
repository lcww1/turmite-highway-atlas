# LLRRLRRLRLRLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLRLRLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/22c45c91c09ed3dcd804.html#t-b337feebc8540660eb35) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRLRLRLLRLR and one period](../../images/LLRRLRRLRLRLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 210,415,871 | 210,415,872 | 210,415,873 | 148 | (+0, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLRLRLLRLR.lean) proves continuation given the entrance at move 210,415,873. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLRLRLLRLR/highway`, `LLRRLRRLRLRLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLRLRLLRLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLRLRLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLRLRLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLRLRLLRLR 148 0 -2 210415873
```
<!-- /claim-evidence -->
