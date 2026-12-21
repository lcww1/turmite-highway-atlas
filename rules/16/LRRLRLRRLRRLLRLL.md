# LRRLRLRRLRRLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLRRLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6c9bb8dab2db9afa5666.html#t-b4ae3bd2f220b458fbac) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRRLRRLLRLL and one period](../../images/LRRLRLRRLRRLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,230,391,615 | 4,230,391,616 | 4,230,391,617 | 284 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRRLRRLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRRLRRLLRLL.lean) proves continuation given the entrance at move 4,230,391,617. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLRRLLRLL/highway`, `LRRLRLRRLRRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLRRLLRLL` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLRRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLRRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLRRLLRLL 284 2 2 4230391617
```
<!-- /claim-evidence -->
