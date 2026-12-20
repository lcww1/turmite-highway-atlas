# LRLLLRLRLRRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRLRRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5a5ae8cfc23fe1129dd9.html#t-19c4b325f566e6bdd58a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRLRLRRRRLRL and one period](../../images/LRLLLRLRLRRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 286,855,863 | 286,855,864 | 286,855,865 | 240 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRLRLRRRRLRL.lean) proves continuation given the entrance at move 286,855,865. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRLRRRRLRL/highway`, `LRLLLRLRLRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRLRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRLRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRLRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRLRRRRLRL 240 -2 -2 286855865
```
<!-- /claim-evidence -->
