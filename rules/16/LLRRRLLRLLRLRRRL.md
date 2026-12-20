# LLRRRLLRLLRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f0d649661cec69f47794.html#t-65bc6760e2211421a2b2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLLRLRRRL and one period](../../images/LLRRRLLRLLRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 337,102,197 | 337,102,198 | 337,102,474 | 288 | (+0, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLLRLRRRL.lean) proves continuation given the entrance at move 337,102,474. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLRLRRRL/highway`, `LLRRRLLRLLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLRLRRRL 288 0 4 337102474
```
<!-- /claim-evidence -->
