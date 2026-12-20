# LLLLLRLLLRLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLRLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8fd39e6a94ac6bab727e.html#t-f8e33b7cf0d4cf0bc4f6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLLRLLRRRL and one period](../../images/LLLLLRLLLRLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 525,158,941 | 525,158,942 | 525,158,942 | 360 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLLRLLRRRL.lean) proves continuation given the entrance at move 525,158,942. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLRLLRRRL/highway`, `LLLLLRLLLRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLRLLRRRL 360 2 2 525158942
```
<!-- /claim-evidence -->
