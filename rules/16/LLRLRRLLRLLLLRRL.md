# LLRLRRLLRLLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRLLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e4a008cf6d3243b5814c.html#t-69435952a7046c4cee5d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLLRLLLLRRL and one period](../../images/LLRLRRLLRLLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 13,402,460,920 | 13,402,460,921 | 13,402,461,565 | 784 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLLRLLLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLLRLLLLRRL.lean) proves continuation given the entrance at move 13,402,461,565. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRLLLLRRL/highway`, `LLRLRRLLRLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRLLLLRRL 784 4 4 13402461565
```
<!-- /claim-evidence -->
