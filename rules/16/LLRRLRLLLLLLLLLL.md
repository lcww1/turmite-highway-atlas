# LLRRLRLLLLLLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLLLLLLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-87f6220c96d89b6d161e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLLLLLLLLLL and one period](../../images/LLRRLRLLLLLLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 30,665,657,178 | 30,665,657,179 | 30,665,657,179 | 628 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLLLLLLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLLLLLLLLLL.lean) proves continuation given the entrance at move 30,665,657,179. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLLLLLLLLLL/highway`, `LLRRLRLLLLLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLLLLLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLLLLLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLLLLLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLLLLLLLLLL 628 -2 2 30665657179
```
<!-- /claim-evidence -->
