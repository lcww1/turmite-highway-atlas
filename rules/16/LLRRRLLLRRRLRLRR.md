# LLRRRLLLRRRLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRRRLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-cea905df1610c9b5d111) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLRRRLRLRR and one period](../../images/LLRRRLLLRRRLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 74,811,783,519 | 74,811,783,520 | 74,811,783,809 | 304 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLLRRRLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLRRRLRLRR.lean) proves continuation given the entrance at move 74,811,783,809. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRRRLRLRR/highway`, `LLRRRLLLRRRLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRRRLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRRRLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRRRLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRRRLRLRR 304 -2 2 74811783809
```
<!-- /claim-evidence -->
