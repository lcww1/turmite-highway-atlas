# LLRLRLRRLLLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/acf250d4077a893a2357.html#t-a0cc73960c368a069fc0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLLRRRLR and one period](../../images/LLRLRLRRLLLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 201,276,861 | 201,276,862 | 201,276,913 | 260 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLLRRRLR.lean) proves continuation given the entrance at move 201,276,913. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLRRRLR/highway`, `LLRLRLRRLLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLRRRLR 260 2 -2 201276913
```
<!-- /claim-evidence -->
