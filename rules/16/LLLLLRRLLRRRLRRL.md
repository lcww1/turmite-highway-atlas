# LLLLLRRLLRRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLLRRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-290c4f5b8ec8d77c3513) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRLLRRRLRRL and one period](../../images/LLLLLRRLLRRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 715,636,411 | 715,636,412 | 715,636,413 | 344 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRLLRRRLRRL.lean) proves continuation given the entrance at move 715,636,413. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLLRRRLRRL/highway`, `LLLLLRRLLRRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLLRRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLLRRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLLRRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLLRRRLRRL 344 -2 -2 715636413
```
<!-- /claim-evidence -->
