# LLRLRLRRLRLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLRLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2d7945247bc540c67145.html#t-4d81095c3324799d10bd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLRLLRLLL and one period](../../images/LLRLRLRRLRLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 347,042,897 | 347,042,898 | 347,042,903 | 200 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLRLLRLLL.lean) proves continuation given the entrance at move 347,042,903. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLRLLRLLL/highway`, `LLRLRLRRLRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLRLLRLLL 200 -2 2 347042903
```
<!-- /claim-evidence -->
