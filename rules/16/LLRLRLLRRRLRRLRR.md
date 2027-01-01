# LLRLRLLRRRLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRRLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4bd5c98fde59c70cd74.html#t-a46ed71351130582b547) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRRRLRRLRR and one period](../../images/LLRLRLLRRRLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 62,560,936,569 | 62,560,936,570 | 62,560,936,570 | 296 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRRRLRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRRLRRLRR.lean) proves continuation given the entrance at move 62,560,936,570. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRRLRRLRR/highway`, `LLRLRLLRRRLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRRLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRRLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRRLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRRLRRLRR 296 2 -2 62560936570
```
<!-- /claim-evidence -->
