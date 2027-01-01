# LRLLRRLRLLRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLRLLRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/87cfd27b6f0983802cf9.html#t-3cd039c1ebca71117aa0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLRLLRRLLRL and one period](../../images/LRLLRRLRLLRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 98,348,076,989 | 98,348,076,990 | 98,348,076,994 | 1,144 | (-6, +8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLRLLRRLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLRLLRRLLRL.lean) proves continuation given the entrance at move 98,348,076,994. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLRLLRRLLRL/highway`, `LRLLRRLRLLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLRLLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLLRRLRLLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLRLLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLRLLRRLLRL 1144 -6 8 98348076994
```
<!-- /claim-evidence -->
