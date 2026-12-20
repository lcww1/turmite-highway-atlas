# LRLRRLLLRLRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLLRLRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-6beab5c09eb936658c78) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLLLRLRRRLRL and one period](../../images/LRLRRLLLRLRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 613,527,675 | 613,527,676 | 613,527,676 | 188 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLLLRLRRRLRL.lean) proves continuation given the entrance at move 613,527,676. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLLRLRRRLRL/highway`, `LRLRRLLLRLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLLRLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLLLRLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLLRLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLLRLRRRLRL 188 -2 -2 613527676
```
<!-- /claim-evidence -->
