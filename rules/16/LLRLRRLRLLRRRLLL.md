# LLRLRRLRLLRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fefcd60995448b7a1d2a.html#t-41cee95758a10d4e0862) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRRRLLL and one period](../../images/LLRLRRLRLLRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 203,028,067 | 203,028,068 | 203,028,068 | 272 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRRRLLL.lean) proves continuation given the entrance at move 203,028,068. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRRRLLL/highway`, `LLRLRRLRLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRRRLLL 272 2 -2 203028068
```
<!-- /claim-evidence -->
