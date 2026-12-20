# LLLRRRLRRRRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRRRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-181e9f2d916860d24b1b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRRRRLLRRL and one period](../../images/LLLRRRLRRRRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 956,885,123 | 956,885,124 | 956,885,252 | 130 | (-1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRRRRLLRRL.lean) proves continuation given the entrance at move 956,885,252. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRRRLLRRL/highway`, `LLLRRRLRRRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRRRLLRRL 130 -1 -1 956885252
```
<!-- /claim-evidence -->
