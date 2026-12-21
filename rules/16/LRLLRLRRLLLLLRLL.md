# LRLLRLRRLLLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLLLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a511c91007fefa569a47.html#t-b1cceca10f3b395f4e10) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLLLLLRLL and one period](../../images/LRLLRLRRLLLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,418,881,684 | 1,418,881,685 | 1,418,881,686 | 33,136 | (+66, -66) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRRLLLLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLLLLLRLL.lean) proves continuation given the entrance at move 1,418,881,686. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLLLLLRLL/highway`, `LRLLRLRRLLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLLLLLRLL 33136 66 -66 1418881686
```
<!-- /claim-evidence -->
