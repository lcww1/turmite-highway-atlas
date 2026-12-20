# LLRRLRLRLLRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-753ee49087b5b841f5fb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLLRLLLLR and one period](../../images/LLRRLRLRLLRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 139,750,759 | 139,750,760 | 139,750,935 | 178 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLLRLLLLR.lean) proves continuation given the entrance at move 139,750,935. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLRLLLLR/highway`, `LLRRLRLRLLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLRLLLLR 178 1 1 139750935
```
<!-- /claim-evidence -->
