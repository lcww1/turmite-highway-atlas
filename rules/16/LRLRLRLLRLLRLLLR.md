# LRLRLRLLRLLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRLLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/005dc268d6ae10278a4e.html#t-e3a8fad4ed2941ca85cc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRLLRLLLR and one period](../../images/LRLRLRLLRLLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 792,990,735 | 792,990,736 | 792,990,741 | 228 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRLLRLLLR.lean) proves continuation given the entrance at move 792,990,741. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRLLRLLLR/highway`, `LRLRLRLLRLLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRLLRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRLLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRLLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRLLRLLLR 228 -2 2 792990741
```
<!-- /claim-evidence -->
