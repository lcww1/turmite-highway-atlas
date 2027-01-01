# LLLLRRRLRLRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLRLRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-d69e4cf8e429dc4e066a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLRLRLLLRL and one period](../../images/LLLLRRRLRLRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 78,081,368,175 | 78,081,368,176 | 78,081,368,369 | 472 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRLRLRLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLRLRLLLRL.lean) proves continuation given the entrance at move 78,081,368,369. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLRLRLLLRL/highway`, `LLLLRRRLRLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLRLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLRLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLRLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLRLRLLLRL 472 2 2 78081368369
```
<!-- /claim-evidence -->
