# LRLRRRLRLLRRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLLRRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/59de636427b437fc165e.html#t-48bf2633df1f5fc4c00d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRLLRRLRRR and one period](../../images/LRLRRRLRLLRRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 806,624,351 | 806,624,352 | 806,624,352 | 236 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRLLRRLRRR.lean) proves continuation given the entrance at move 806,624,352. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLLRRLRRR/highway`, `LRLRRRLRLLRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLLRRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLLRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLLRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLLRRLRRR 236 -2 2 806624352
```
<!-- /claim-evidence -->
