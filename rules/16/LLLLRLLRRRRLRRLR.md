# LLLLRLLRRRRLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLRRRRLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/b3a6b516c89742abc096.html#t-a9c0bbc883a73067621a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLRRRRLRRLR and one period](../../images/LLLLRLLRRRRLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,126,593,465 | 1,126,593,466 | 1,126,593,466 | 320 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLLRRRRLRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLRRRRLRRLR.lean) proves continuation given the entrance at move 1,126,593,466. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLRRRRLRRLR/highway`, `LLLLRLLRRRRLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLRRRRLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLRRRRLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLRRRRLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLRRRRLRRLR 320 -2 2 1126593466
```
<!-- /claim-evidence -->
