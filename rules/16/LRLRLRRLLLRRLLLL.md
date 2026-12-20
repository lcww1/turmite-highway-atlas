# LRLRLRRLLLRRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ca6787d5d0184fd8d81e.html#t-b7febd4afdcba80bdf43) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLLLRRLLLL and one period](../../images/LRLRLRRLLLRRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 223,793,113 | 223,793,114 | 223,793,122 | 524 | (+8, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLLLRRLLLL.lean) proves continuation given the entrance at move 223,793,122. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRRLLLL/highway`, `LRLRLRRLLLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRRLLLL 524 8 0 223793122
```
<!-- /claim-evidence -->
