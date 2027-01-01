# LRLLRRLRRLLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRRLLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/515571e894a48ba63650.html#t-75b102886f2ddf077d58) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRRLLLRRRR and one period](../../images/LRLLRRLRRLLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 21,132,274,683 | 21,132,274,684 | 21,132,274,685 | 492 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRRLLLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRRLLLRRRR.lean) proves continuation given the entrance at move 21,132,274,685. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRRLLLRRRR/highway`, `LRLLRRLRRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRRLLLRRRR 492 4 4 21132274685
```
<!-- /claim-evidence -->
