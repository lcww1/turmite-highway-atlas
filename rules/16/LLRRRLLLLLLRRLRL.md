# LLRRRLLLLLLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLLLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-92cb68748b4873909009) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLLLLRRLRL and one period](../../images/LLRRRLLLLLLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 100,393,043 | 100,393,044 | 100,393,112 | 172 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLLLLRRLRL.lean) proves continuation given the entrance at move 100,393,112. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLLLRRLRL/highway`, `LLRRRLLLLLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLLLRRLRL 172 2 -2 100393112
```
<!-- /claim-evidence -->
