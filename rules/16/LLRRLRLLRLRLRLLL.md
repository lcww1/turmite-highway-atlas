# LLRRLRLLRLRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLRLRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-cc813600f0ca35cf8a1a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLRLRLRLLL and one period](../../images/LLRRLRLLRLRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 239,280,080 | 239,280,081 | 239,280,107 | 252 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLRLRLRLLL.lean) proves continuation given the entrance at move 239,280,107. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLRLRLRLLL/highway`, `LLRRLRLLRLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLRLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLRLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLRLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLRLRLRLLL 252 -2 -2 239280107
```
<!-- /claim-evidence -->
