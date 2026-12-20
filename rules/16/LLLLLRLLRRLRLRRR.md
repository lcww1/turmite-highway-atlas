# LLLLLRLLRRLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLRRLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9adeca99dbc92b95488b.html#t-9279878eab57317aa719) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLRRLRLRRR and one period](../../images/LLLLLRLLRRLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 134,350,419 | 134,350,420 | 134,350,422 | 296 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLRRLRLRRR.lean) proves continuation given the entrance at move 134,350,422. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLRRLRLRRR/highway`, `LLLLLRLLRRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLRRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLRRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLRRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLRRLRLRRR 296 2 -2 134350422
```
<!-- /claim-evidence -->
