# LLLRRRLRLLRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRLLRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-54b28b7888f9715fabc8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRLLRRRLRL and one period](../../images/LLLRRRLRLLRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 7,148,556,101 | 7,148,556,102 | 7,148,556,102 | 296 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLRLLRRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRLLRRRLRL.lean) proves continuation given the entrance at move 7,148,556,102. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRLLRRRLRL/highway`, `LLLRRRLRLLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRLLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRLLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRLLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRLLRRRLRL 296 2 -2 7148556102
```
<!-- /claim-evidence -->
