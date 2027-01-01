# LLRRRLRRLRRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLRRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-a2ab90eb9517b480d5a7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRLRRLLRRL and one period](../../images/LLRRRLRRLRRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 34,298,935,531 | 34,298,935,532 | 34,298,935,532 | 212 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRRLRRLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLRRLLRRL.lean) proves continuation given the entrance at move 34,298,935,532. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLRRLLRRL/highway`, `LLRRRLRRLRRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLRRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLRRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLRRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLRRLLRRL 212 2 -2 34298935532
```
<!-- /claim-evidence -->
