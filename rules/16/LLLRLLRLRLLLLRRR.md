# LLLRLLRLRLLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/13636a23ef3eb5c142e7.html#t-e406ef23bcea4651daaf) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLRLLLLRRR and one period](../../images/LLLRLLRLRLLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 40,007,206,090 | 40,007,206,091 | 40,007,206,367 | 280 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLRLLLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRLLLLRRR.lean) proves continuation given the entrance at move 40,007,206,367. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLLLLRRR/highway`, `LLLRLLRLRLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLLLLRRR 280 -2 -2 40007206367
```
<!-- /claim-evidence -->
