# LLRLRLLRRLRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/54895095de5b9e841901.html#t-0d394490c252945c2d90) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRLRLLLRL and one period](../../images/LLRLRLLRRLRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 48,317,212,805 | 48,317,212,806 | 48,317,212,806 | 316 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRRLRLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRLRLLLRL.lean) proves continuation given the entrance at move 48,317,212,806. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLRLLLRL/highway`, `LLRLRLLRRLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLRLLLRL 316 -2 -2 48317212806
```
<!-- /claim-evidence -->
