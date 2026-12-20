# LLLRRRLLRLLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRLLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1d851dbffa944d32df0e.html#t-76168cc20ff146ad22d5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLLRLLLLRRL and one period](../../images/LLLRRRLLRLLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 355,136,687 | 355,136,688 | 355,136,822 | 632 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLLRLLLLRRL.lean) proves continuation given the entrance at move 355,136,822. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRLLLLRRL/highway`, `LLLRRRLLRLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRLLLLRRL 632 -4 4 355136822
```
<!-- /claim-evidence -->
