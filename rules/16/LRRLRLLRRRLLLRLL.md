# LRRLRLLRRRLLLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLLRRRLLLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/de7311697a1301c4fb9a.html#t-b8b400b782b0ba1bc21a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLLRRRLLLRLL and one period](../../images/LRRLRLLRRRLLLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 34,885,324,525 | 34,885,324,526 | 34,885,324,768 | 256 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLLRRRLLLRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLLRRRLLLRLL.lean) proves continuation given the entrance at move 34,885,324,768. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLLRRRLLLRLL/highway`, `LRRLRLLRRRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLLRRRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LRRLRLLRRRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLLRRRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLLRRRLLLRLL 256 -2 -2 34885324768
```
<!-- /claim-evidence -->
