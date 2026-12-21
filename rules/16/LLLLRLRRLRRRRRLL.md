# LLLLRLRRLRRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRRLRRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html#t-c4c27e8265112b5bdfcc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRRLRRRRRLL and one period](../../images/LLLLRLRRLRRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,584,822,264 | 1,584,822,265 | 1,584,822,505 | 280 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRRLRRRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRRLRRRRRLL.lean) proves continuation given the entrance at move 1,584,822,505. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRRLRRRRRLL/highway`, `LLLLRLRRLRRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRRLRRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRLRRLRRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRRLRRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRRLRRRRRLL 280 -2 -2 1584822505
```
<!-- /claim-evidence -->
