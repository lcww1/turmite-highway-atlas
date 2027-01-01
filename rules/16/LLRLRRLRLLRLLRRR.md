# LLRLRRLRLLRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/ec8a3ba3c03db6181877.html#t-537ccfda09fae2186878) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRLLRRR and one period](../../images/LLRLRRLRLLRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 13,887,821,516 | 13,887,821,517 | 13,887,821,517 | 792 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLLRLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRLLRRR.lean) proves continuation given the entrance at move 13,887,821,517. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRLLRRR/highway`, `LLRLRRLRLLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRLLRRR 792 -6 -6 13887821517
```
<!-- /claim-evidence -->
