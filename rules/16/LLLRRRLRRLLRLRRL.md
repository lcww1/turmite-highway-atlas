# LLLRRRLRRLLRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRLLRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-381e55897480b69e2861) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRRLLRLRRL and one period](../../images/LLLRRRLRRLLRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 749,211,982 | 749,211,983 | 749,211,983 | 114 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRRLLRLRRL.lean) proves continuation given the entrance at move 749,211,983. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRLLRLRRL/highway`, `LLLRRRLRRLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRLLRLRRL 114 1 1 749211983
```
<!-- /claim-evidence -->
