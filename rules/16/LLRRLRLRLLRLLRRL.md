# LLRRLRLRLLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-7a86f8fbfc5aee6b5898) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLLRLLRRL and one period](../../images/LLRRLRLRLLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 209,555,659 | 209,555,660 | 209,555,880 | 224 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLLRLLRRL.lean) proves continuation given the entrance at move 209,555,880. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLRLLRRL/highway`, `LLRRLRLRLLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLRLLRRL 224 -2 2 209555880
```
<!-- /claim-evidence -->
