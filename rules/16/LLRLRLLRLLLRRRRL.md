# LLRLRLLRLLLRRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLLLRRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e8447f37860cf2022049.html#t-514acd439d0378e3b6ba) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLLLRRRRL and one period](../../images/LLRLRLLRLLLRRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 39,391,450,150 | 39,391,450,151 | 39,391,450,151 | 764 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRLLLRRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLLLRRRRL.lean) proves continuation given the entrance at move 39,391,450,151. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLLLRRRRL/highway`, `LLRLRLLRLLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLLLRRRRL 764 -4 4 39391450151
```
<!-- /claim-evidence -->
