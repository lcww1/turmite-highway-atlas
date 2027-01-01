# LLLRRRRRLLRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRRRLLRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-9fd71a6c56fd6521531e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRRRLLRLRLRL and one period](../../images/LLLRRRRRLLRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 73,269,083,596 | 73,269,083,597 | 73,269,083,614 | 510 | (+3, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRRRLLRLRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRRRLLRLRLRL.lean) proves continuation given the entrance at move 73,269,083,614. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRRRLLRLRLRL/highway`, `LLLRRRRRLLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRRRLLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRRRRLLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRRRLLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRRRLLRLRLRL 510 3 3 73269083614
```
<!-- /claim-evidence -->
