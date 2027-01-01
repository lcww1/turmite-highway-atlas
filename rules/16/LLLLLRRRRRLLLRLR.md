# LLLLLRRRRRLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRRRLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7516e73bb2a533088ba0.html#t-04b6f32c338648c6dca5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRRRRLLLRLR and one period](../../images/LLLLLRRRRRLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 36,744,070,206 | 36,744,070,207 | 36,744,070,220 | 1,104 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRRRRRLLLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRRRRLLLRLR.lean) proves continuation given the entrance at move 36,744,070,220. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRRRLLLRLR/highway`, `LLLLLRRRRRLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRRRLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRRRLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRRRLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRRRLLLRLR 1104 4 4 36744070220
```
<!-- /claim-evidence -->
