# LLRLRLLRLRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ec9066d8d5dff1fd257.html#t-097eea3c91097f8df8a1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLRLRLLRL and one period](../../images/LLRLRLLRLRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 826,762,744 | 826,762,745 | 826,762,754 | 260 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLRLRLLRL.lean) proves continuation given the entrance at move 826,762,754. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRLRLLRL/highway`, `LLRLRLLRLRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRLRLLRL 260 -2 2 826762754
```
<!-- /claim-evidence -->
