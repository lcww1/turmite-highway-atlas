# LLLLRRRLLLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLLLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3cbb08c74bbd00e8b5ad.html#t-8c289fcbd62c27b9b415) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLLLRLLRRL and one period](../../images/LLLLRRRLLLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 12,092,486,105 | 12,092,486,106 | 12,092,486,340 | 992 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRLLLRLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLLLRLLRRL.lean) proves continuation given the entrance at move 12,092,486,340. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLLLRLLRRL/highway`, `LLLLRRRLLLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLLLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLLLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLLLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLLLRLLRRL 992 -4 4 12092486340
```
<!-- /claim-evidence -->
