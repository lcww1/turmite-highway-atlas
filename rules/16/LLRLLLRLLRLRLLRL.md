# LLRLLLRLLRLRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLLRLRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6a93c7e34c591c18036b.html#t-b4acd30a095d8e2d4cd2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRLLRLRLLRL and one period](../../images/LLRLLLRLLRLRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 49,461,997,068 | 49,461,997,069 | 49,461,997,071 | 360 | (-4, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLLLRLLRLRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRLLRLRLLRL.lean) proves continuation given the entrance at move 49,461,997,071. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLLRLRLLRL/highway`, `LLRLLLRLLRLRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLLRLRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLLRLRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLLRLRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLLRLRLLRL 360 -4 0 49461997071
```
<!-- /claim-evidence -->
