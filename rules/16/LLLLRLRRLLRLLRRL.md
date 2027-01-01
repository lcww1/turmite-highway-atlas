# LLLLRLRRLLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRRLLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9a43aabce253e908c06a.html#t-2d4f0f81910a15935dd3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRRLLRLLRRL and one period](../../images/LLLLRLRRLLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 56,406,113,028 | 56,406,113,029 | 56,406,113,374 | 716 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRRLLRLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRRLLRLLRRL.lean) proves continuation given the entrance at move 56,406,113,374. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRLLRLLRRL/highway`, `LLLLRLRRLLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRLLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRLLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRLLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRLLRLLRRL 716 -4 -4 56406113374
```
<!-- /claim-evidence -->
