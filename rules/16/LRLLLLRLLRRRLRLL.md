# LRLLLLRLLRRRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLLRLLRRRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/badd61b063ed2cbb3d22.html#t-07b817e14b4f6dfd66a8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLLRLLRRRLRLL and one period](../../images/LRLLLLRLLRRRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,363,846,996 | 3,363,846,997 | 3,363,847,059 | 832 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLLRLLRRRLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLLRLLRRRLRLL.lean) proves continuation given the entrance at move 3,363,847,059. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLLRLLRRRLRLL/highway`, `LRLLLLRLLRRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLLRLLRRRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLLLLRLLRRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLLRLLRRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLLRLLRRRLRLL 832 4 -4 3363847059
```
<!-- /claim-evidence -->
