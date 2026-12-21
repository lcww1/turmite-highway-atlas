# LLLRRLRLLRRRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLRRRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/98919a2818d708d9559a.html#t-ed377334553a29a3591c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRLLRRRRLLL and one period](../../images/LLLRRLRLLRRRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,114,368,104 | 1,114,368,105 | 1,114,368,105 | 1,400 | (+6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLRLLRRRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLLRRRRLLL.lean) proves continuation given the entrance at move 1,114,368,105. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLRRRRLLL/highway`, `LLLRRLRLLRRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLRRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLRRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLRRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLRRRRLLL 1400 6 6 1114368105
```
<!-- /claim-evidence -->
