# LLRRRLLLLLLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLLLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0975ab8efe31505b3986.html#t-e36b01ee9d8c9ab31786) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLLLLRLRLL and one period](../../images/LLRRRLLLLLLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 287,757,808 | 287,757,809 | 287,757,810 | 228 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLLLLRLRLL.lean) proves continuation given the entrance at move 287,757,810. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLLLRLRLL/highway`, `LLRRRLLLLLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLLLRLRLL 228 -2 2 287757810
```
<!-- /claim-evidence -->
