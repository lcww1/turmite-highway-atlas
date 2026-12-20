# LLRLRLRRLLLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/81e5c7b66cd950182c39.html#t-e43016492717f529f6bb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLLRLLRL and one period](../../images/LLRLRLRRLLLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 347,377,824 | 347,377,825 | 347,377,825 | 260 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLLRLLRL.lean) proves continuation given the entrance at move 347,377,825. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLRLLRL/highway`, `LLRLRLRRLLLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLRLLRL 260 -2 -2 347377825
```
<!-- /claim-evidence -->
