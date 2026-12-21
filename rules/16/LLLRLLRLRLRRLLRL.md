# LLLRLLRLRLRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/329dd723830f285f349d.html#t-5d6a78822a9acfb969df) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRLRRLLRL and one period](../../images/LLLRLLRLRLRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,123,758,460 | 1,123,758,461 | 1,123,758,462 | 594 | (+1, +5) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLRLRRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRLRRLLRL.lean) proves continuation given the entrance at move 1,123,758,462. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLRRLLRL/highway`, `LLLRLLRLRLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLRRLLRL 594 1 5 1123758462
```
<!-- /claim-evidence -->
