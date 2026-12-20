# LLLRLLLLRRRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRRRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eaffd91fe1c895ed96f8.html#t-930aaf0e0da14ea6d4df) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLRRRLRRRR and one period](../../images/LLLRLLLLRRRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 651,677,985 | 651,677,986 | 651,677,987 | 304 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLRRRLRRRR.lean) proves continuation given the entrance at move 651,677,987. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRRRLRRRR/highway`, `LLLRLLLLRRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRRRLRRRR 304 2 2 651677987
```
<!-- /claim-evidence -->
