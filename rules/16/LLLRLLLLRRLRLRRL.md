# LLLRLLLLRRLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRRLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ac62f36d66bf401cc800.html#t-d5d3d4762c73d47cfd73) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLRRLRLRRL and one period](../../images/LLLRLLLLRRLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 916,712,475 | 916,712,476 | 916,712,476 | 872 | (-2, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLRRLRLRRL.lean) proves continuation given the entrance at move 916,712,476. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRRLRLRRL/highway`, `LLLRLLLLRRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRRLRLRRL 872 -2 -6 916712476
```
<!-- /claim-evidence -->
