# LLLRLLRRRLRRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRRLRRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/85f244273a86a564b2f4.html#t-b0f4ede2735913f5c8da) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRRLRRLLLR and one period](../../images/LLLRLLRRRLRRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 161,100,093 | 161,100,094 | 161,100,094 | 196 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRRLRRLLLR.lean) proves continuation given the entrance at move 161,100,094. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRRLRRLLLR/highway`, `LLLRLLRRRLRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRRLRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRRLRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRRLRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRRLRRLLLR 196 2 2 161100094
```
<!-- /claim-evidence -->
