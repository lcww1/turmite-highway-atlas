# LRLRRRLRRLLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/8c4b3e32916b848c13d3.html#t-8c5310bc08f4ff04723f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLRRLLRLLRL and one period](../../images/LRLRRRLRRLLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,975,705,403 | 3,975,705,404 | 3,975,705,412 | 696 | (+2, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLRRLLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRRLLRLLRL.lean) proves continuation given the entrance at move 3,975,705,412. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLLRLLRL/highway`, `LRLRRRLRRLLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLLRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLLRLLRL 696 2 6 3975705412
```
<!-- /claim-evidence -->
