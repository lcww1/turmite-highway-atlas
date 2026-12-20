# LRLLRRLRLRLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLRLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5a5ae8cfc23fe1129dd9.html#t-8603af08b6aa311fa4d7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRLRLRLLLL and one period](../../images/LRLLRRLRLRLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 301,367,439 | 301,367,440 | 301,367,658 | 224 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRLRLRLLLL.lean) proves continuation given the entrance at move 301,367,658. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLRLRLLLL/highway`, `LRLLRRLRLRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLRLRLLLL 224 2 -2 301367658
```
<!-- /claim-evidence -->
