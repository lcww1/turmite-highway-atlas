# LLLRRLRRLLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRRLLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-723e49246d3e2a74c42b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRRLLLRLLLL and one period](../../images/LLLRRLRRLLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 85,832,287,120 | 85,832,287,121 | 85,832,287,278 | 158 | (-1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLRRLLLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRRLLLRLLLL.lean) proves continuation given the entrance at move 85,832,287,278. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRRLLLRLLLL/highway`, `LLLRRLRRLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRRLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRRLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRRLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRRLLLRLLLL 158 -1 1 85832287278
```
<!-- /claim-evidence -->
