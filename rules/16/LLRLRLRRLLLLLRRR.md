# LLRLRLRRLLLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/acf250d4077a893a2357.html#t-a0cc73960c368a069fc0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLLLLRRR and one period](../../images/LLRLRLRRLLLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 148,035,881 | 148,035,882 | 148,035,884 | 260 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLLLLRRR.lean) proves continuation given the entrance at move 148,035,884. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLLLRRR/highway`, `LLRLRLRRLLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLLLRRR 260 -2 2 148035884
```
<!-- /claim-evidence -->
