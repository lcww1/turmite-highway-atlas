# LLLRLLLLRRRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRRRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eaffd91fe1c895ed96f8.html#t-07be8b48f0c0c729962e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLRRRLRRRL and one period](../../images/LLLRLLLLRRRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,141,340,181 | 1,141,340,182 | 1,141,340,183 | 304 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLLLRRRLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLRRRLRRRL.lean) proves continuation given the entrance at move 1,141,340,183. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRRRLRRRL/highway`, `LLLRLLLLRRRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRRRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRRRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRRRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRRRLRRRL 304 -2 -2 1141340183
```
<!-- /claim-evidence -->
