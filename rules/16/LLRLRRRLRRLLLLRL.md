# LLRLRRRLRRLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRRLRRLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7b911066f00f04fcda55.html#t-df8458c70ab156e6ce9d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRRLRRLLLLRL and one period](../../images/LLRLRRRLRRLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 35,278,732,311 | 35,278,732,312 | 35,278,732,314 | 4,800 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRRLRRLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRRLRRLLLLRL.lean) proves continuation given the entrance at move 35,278,732,314. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRRLRRLLLLRL/highway`, `LLRLRRRLRRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRRLRRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRRLRRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRRLRRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRRLRRLLLLRL 4800 8 -8 35278732314
```
<!-- /claim-evidence -->
