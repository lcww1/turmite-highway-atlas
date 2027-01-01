# LLRRLLRRRRLLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRRRLLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-4e6c4e0fdcaa84da90ec) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRRRRLLRLRL and one period](../../images/LLRRLLRRRRLLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 17,543,234,889 | 17,543,234,890 | 17,543,234,893 | 382 | (-3, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLRRRRLLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRRRRLLRLRL.lean) proves continuation given the entrance at move 17,543,234,893. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRRRLLRLRL/highway`, `LLRRLLRRRRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRRRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRRRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRRRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRRRLLRLRL 382 -3 3 17543234893
```
<!-- /claim-evidence -->
