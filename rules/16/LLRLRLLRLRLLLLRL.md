# LLRLRLLRLRLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLRLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b450397e3ba599794696.html#t-3e53177720c4a9c3ae35) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLRLLLLRL and one period](../../images/LLRLRLLRLRLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 201,307,242 | 201,307,243 | 201,307,243 | 416 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLRLLLLRL.lean) proves continuation given the entrance at move 201,307,243. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLRLLLLRL/highway`, `LLRLRLLRLRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLRLLLLRL 416 -2 2 201307243
```
<!-- /claim-evidence -->
