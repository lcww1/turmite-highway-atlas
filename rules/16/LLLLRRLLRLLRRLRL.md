# LLLLRRLLRLLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRLLRLLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-d5c6b46b272a748e4271) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRLLRLLRRLRL and one period](../../images/LLLLRRLLRLLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 127,787,293 | 127,787,294 | 127,787,294 | 138 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRLLRLLRRLRL.lean) proves continuation given the entrance at move 127,787,294. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRLLRLLRRLRL/highway`, `LLLLRRLLRLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRLLRLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRLLRLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRLLRLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRLLRLLRRLRL 138 1 1 127787294
```
<!-- /claim-evidence -->
