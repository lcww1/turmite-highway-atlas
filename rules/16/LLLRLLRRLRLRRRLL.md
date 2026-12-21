# LLLRLLRRLRLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b450397e3ba599794696.html#t-54d5ecd0bb1e411dece7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRRLRLRRRLL and one period](../../images/LLLRLLRRLRLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,644,150,500 | 4,644,150,501 | 4,644,150,505 | 432 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRRLRLRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRLRLRRRLL.lean) proves continuation given the entrance at move 4,644,150,505. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLRRRLL/highway`, `LLLRLLRRLRLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLRRRLL 432 -2 -2 4644150505
```
<!-- /claim-evidence -->
