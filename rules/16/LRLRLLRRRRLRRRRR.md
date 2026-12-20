# LRLRLLRRRRLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLRRRRLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4acd72a80340f98e53e4.html#t-a509b455ccbee6092708) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLRRRRLRRRRR and one period](../../images/LRLRLLRRRRLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 107,794,262 | 107,794,263 | 107,794,277 | 536 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLRRRRLRRRRR.lean) proves continuation given the entrance at move 107,794,277. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLRRRRLRRRRR/highway`, `LRLRLLRRRRLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLRRRRLRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLRRRRLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLRRRRLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLRRRRLRRRRR 536 2 -2 107794277
```
<!-- /claim-evidence -->
