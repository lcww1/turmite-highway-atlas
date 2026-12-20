# LLLLLLLRLLLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRLLLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a47b63448bbfed4cf5e3.html#t-268ebb80cf0f26e0b8b6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRLLLLLLRL and one period](../../images/LLLLLLLRLLLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 373,287,249 | 373,287,250 | 373,287,250 | 1,276 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRLLLLLLRL.lean) proves continuation given the entrance at move 373,287,250. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRLLLLLLRL/highway`, `LLLLLLLRLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRLLLLLLRL 1276 -6 6 373287250
```
<!-- /claim-evidence -->
