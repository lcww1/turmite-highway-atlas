# LLLLLRRRLLRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRLLRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7b314c0bb506115643fc.html#t-e3525d3393e403d4b805) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRRLLRRLLRL and one period](../../images/LLLLLRRRLLRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 760,980,643 | 760,980,644 | 760,980,644 | 6,848 | (+16, -16) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRRLLRRLLRL.lean) proves continuation given the entrance at move 760,980,644. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRLLRRLLRL/highway`, `LLLLLRRRLLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRLLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRLLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRLLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRLLRRLLRL 6848 16 -16 760980644
```
<!-- /claim-evidence -->
