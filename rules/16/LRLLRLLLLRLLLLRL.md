# LRLLRLLLLRLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLLLRLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/74288bd4b835e26126d1.html#t-7f48fd4fd442c66dc9b8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLLLLRLLLLRL and one period](../../images/LRLLRLLLLRLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 206,793,434 | 206,793,435 | 206,793,447 | 346 | (+3, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLLLRLLLLRL.lean) proves continuation given the entrance at move 206,793,447. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLLLRLLLLRL/highway`, `LRLLRLLLLRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLLLRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRLLLLRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLLLRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLLLRLLLLRL 346 3 1 206793447
```
<!-- /claim-evidence -->
