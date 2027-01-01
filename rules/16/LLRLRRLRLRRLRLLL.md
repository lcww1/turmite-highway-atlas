# LLRLRRLRLRRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9779b23abcbe8d064e4f.html#t-fe096720d16b4d61a39e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRRLRLLL and one period](../../images/LLRLRRLRLRRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 12,579,289,819 | 12,579,289,820 | 12,579,289,820 | 336 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLRRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRRLRLLL.lean) proves continuation given the entrance at move 12,579,289,820. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRLRLLL/highway`, `LLRLRRLRLRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRLRLLL 336 2 -2 12579289820
```
<!-- /claim-evidence -->
