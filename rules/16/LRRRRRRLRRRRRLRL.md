# LRRRRRRLRRRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRRRRLRRRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0975ab8efe31505b3986.html#t-13bb32df9d26e93dc073) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRRRRLRRRRRLRL and one period](../../images/LRRRRRRLRRRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 182,923,745 | 182,923,746 | 182,923,753 | 280 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRRRRLRRRRRLRL.lean) proves continuation given the entrance at move 182,923,753. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRRRRLRRRRRLRL/highway`, `LRRRRRRLRRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRRRRLRRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LRRRRRRLRRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRRRRLRRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRRRRLRRRRRLRL 280 2 2 182923753
```
<!-- /claim-evidence -->
