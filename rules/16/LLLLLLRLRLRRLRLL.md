# LLLLLLRLRLRRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLRLRRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/dd180c845a65b683ce10.html#t-64819bbd9454c0f3d78b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRLRLRRLRLL and one period](../../images/LLLLLLRLRLRRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 494,630,363 | 494,630,364 | 494,630,364 | 566 | (-3, -3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRLRLRRLRLL.lean) proves continuation given the entrance at move 494,630,364. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLRLRRLRLL/highway`, `LLLLLLRLRLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLRLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLRLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLRLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLRLRRLRLL 566 -3 -3 494630364
```
<!-- /claim-evidence -->
