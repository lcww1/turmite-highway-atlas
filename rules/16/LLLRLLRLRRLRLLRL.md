# LLLRLLRLRRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/94f32422c2ac066a8196.html#t-4135f491badd6f21b291) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRRLRLLRL and one period](../../images/LLLRLLRLRRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 776,050,063 | 776,050,064 | 776,050,064 | 448 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRRLRLLRL.lean) proves continuation given the entrance at move 776,050,064. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRRLRLLRL/highway`, `LLLRLLRLRRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRRLRLLRL 448 4 -4 776050064
```
<!-- /claim-evidence -->
