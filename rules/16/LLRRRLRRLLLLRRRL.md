# LLRRRLRRLLLLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLLLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-2bbe6968d2426e38c9dd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRLLLLRRRL and one period](../../images/LLRRRLRRLLLLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 195,079,817 | 195,079,818 | 195,079,835 | 300 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLLLLRRRL.lean) proves continuation given the entrance at move 195,079,835. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLLLRRRL/highway`, `LLRRRLRRLLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLLLRRRL 300 -2 -2 195079835
```
<!-- /claim-evidence -->
