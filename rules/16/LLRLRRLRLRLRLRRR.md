# LLRLRRLRLRLRLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRLRLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9779b23abcbe8d064e4f.html#t-d3b4c0ddcb8a790712e5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLRLRLRRR and one period](../../images/LLRLRRLRLRLRLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 58,745,665,989 | 58,745,665,990 | 58,745,666,306 | 336 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLRLRLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLRLRLRRR.lean) proves continuation given the entrance at move 58,745,666,306. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRLRLRRR/highway`, `LLRLRRLRLRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRLRLRRR 336 -2 -2 58745666306
```
<!-- /claim-evidence -->
