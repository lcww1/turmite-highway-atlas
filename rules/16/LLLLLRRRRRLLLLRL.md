# LLLLLRRRRRLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRRRLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7e8130c227f71ad13913.html#t-cb4def12ca2def8292e8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRRRRLLLLRL and one period](../../images/LLLLLRRRRRLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 210,193,607 | 210,193,608 | 210,193,608 | 1,054 | (+5, -5) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRRRRLLLLRL.lean) proves continuation given the entrance at move 210,193,608. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRRRLLLLRL/highway`, `LLLLLRRRRRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRRRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRRRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRRRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRRRLLLLRL 1054 5 -5 210193608
```
<!-- /claim-evidence -->
