# LLLRRLRLLRRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLRRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/88b5fd47988d3b1103db.html#t-c955c19aba5c76de5522) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRLLRRRRRLL and one period](../../images/LLLRRLRLLRRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 505,041,711 | 505,041,712 | 505,041,712 | 1,060 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLLRRRRRLL.lean) proves continuation given the entrance at move 505,041,712. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLRRRRRLL/highway`, `LLLRRLRLLRRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLRRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLRRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLRRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLRRRRRLL 1060 4 4 505041712
```
<!-- /claim-evidence -->
