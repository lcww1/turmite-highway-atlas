# LRLLRRLLRLLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLRLLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5a5ae8cfc23fe1129dd9.html#t-89222a0b774e7465e0b4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLRLLRRRRL and one period](../../images/LRLLRRLLRLLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 188,227,176 | 188,227,177 | 188,227,178 | 168 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLRLLRRRRL.lean) proves continuation given the entrance at move 188,227,178. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLRLLRRRRL/highway`, `LRLLRRLLRLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLRLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLRLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLRLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLRLLRRRRL 168 -2 2 188227178
```
<!-- /claim-evidence -->
