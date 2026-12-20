# LLRLRLRRLRRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLRRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2d7945247bc540c67145.html#t-3b223c9cccb56a62bbb0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLRRLRLRL and one period](../../images/LLRLRLRRLRRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 445,946,113 | 445,946,114 | 445,946,114 | 176 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLRRLRLRL.lean) proves continuation given the entrance at move 445,946,114. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLRRLRLRL/highway`, `LLRLRLRRLRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLRRLRLRL 176 -2 2 445946114
```
<!-- /claim-evidence -->
