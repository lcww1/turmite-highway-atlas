# LLRRLRLRLLLRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLLRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-501a8ca0bb7460ae432c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLLLRLRLL and one period](../../images/LLRRLRLRLLLRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 855,302,248 | 855,302,249 | 855,302,250 | 300 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLLLRLRLL.lean) proves continuation given the entrance at move 855,302,250. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLLRLRLL/highway`, `LLRRLRLRLLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLLRLRLL 300 -2 2 855302250
```
<!-- /claim-evidence -->
