# LLRLRLLRRRLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRRLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d684e1e829014643216a.html#t-081a5ebc143231457cba) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRRLRRLRL and one period](../../images/LLRLRLLRRRLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 241,175,842 | 241,175,843 | 241,175,843 | 348 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRRLRRLRL.lean) proves continuation given the entrance at move 241,175,843. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRRLRRLRL/highway`, `LLRLRLLRRRLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRRLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRRLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRRLRRLRL 348 -2 -2 241175843
```
<!-- /claim-evidence -->
