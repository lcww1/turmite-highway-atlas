# LLLLRLRLRRRLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLRRRLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e4064a6a8e2b08aad552.html#t-3b71eba1251f7b6e748c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRLRRRLRRLR and one period](../../images/LLLLRLRLRRRLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 192,969,076 | 192,969,077 | 192,969,104 | 212 | (-2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRLRRRLRRLR.lean) proves continuation given the entrance at move 192,969,104. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLRRRLRRLR/highway`, `LLLLRLRLRRRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLRRRLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLRRRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLRRRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLRRRLRRLR 212 -2 0 192969104
```
<!-- /claim-evidence -->
