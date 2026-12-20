# LLLRLLRLLLLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLLLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5240ebe0b9db1485e85e.html#t-69366bccbf11ef1e08d7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLLLRLRRR and one period](../../images/LLLRLLRLLLLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 453,801,768 | 453,801,769 | 453,801,772 | 220 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLLLRLRRR.lean) proves continuation given the entrance at move 453,801,772. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLLLRLRRR/highway`, `LLLRLLRLLLLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLLLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLLLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLLLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLLLRLRRR 220 2 2 453801772
```
<!-- /claim-evidence -->
