# LLRLRLRLLRRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLLRRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6ca95678eb8ebcc43639.html#t-60c82762786d83f7b9dc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRLLRRLRRLL and one period](../../images/LLRLRLRLLRRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 59,185,022,572 | 59,185,022,573 | 59,185,022,573 | 300 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRLLRRLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLLRRLRRLL.lean) proves continuation given the entrance at move 59,185,022,573. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLLRRLRRLL/highway`, `LLRLRLRLLRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLLRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLLRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLLRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLLRRLRRLL 300 2 2 59185022573
```
<!-- /claim-evidence -->
