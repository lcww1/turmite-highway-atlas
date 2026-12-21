# LLLLRRRRRLLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRRRLLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2de2218d1c17b214f394.html#t-817aa2cab6943f930126) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRRRLLRRLRL and one period](../../images/LLLLRRRRRLLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 8,409,532,884 | 8,409,532,885 | 8,409,532,903 | 548 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRRRLLRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRRRLLRRLRL.lean) proves continuation given the entrance at move 8,409,532,903. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRRLLRRLRL/highway`, `LLLLRRRRRLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRRLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRRLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRRLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRRLLRRLRL 548 -2 -2 8409532903
```
<!-- /claim-evidence -->
