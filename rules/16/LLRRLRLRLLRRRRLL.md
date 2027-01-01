# LLRRLRLRLLRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRLRLLRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-30c3923ae04803642255) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRLRLLRRRRLL and one period](../../images/LLRRLRLRLLRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 50,842,780,034 | 50,842,780,035 | 50,842,780,135 | 118 | (-1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRLRLLRRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRLRLLRRRRLL.lean) proves continuation given the entrance at move 50,842,780,135. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRLRLLRRRRLL/highway`, `LLRRLRLRLLRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRLRLLRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLRLRLLRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRLRLLRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRLRLLRRRRLL 118 -1 1 50842780135
```
<!-- /claim-evidence -->
