# LLLLLLLRLLLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRLLLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html#t-856fd207697dcdc25e7b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRLLLLRLLR and one period](../../images/LLLLLLLRLLLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 126,028,622 | 126,028,623 | 126,028,760 | 348 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRLLLLRLLR.lean) proves continuation given the entrance at move 126,028,760. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRLLLLRLLR/highway`, `LLLLLLLRLLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRLLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRLLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRLLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRLLLLRLLR 348 2 -2 126028760
```
<!-- /claim-evidence -->
