# LRLLLRLLRLLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLLRLLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/aa2408c25df6625a81da.html#t-2ce54ee3b593281035a5) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRLLRLLRRRRR and one period](../../images/LRLLLRLLRLLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 14,703,641,773 | 14,703,641,774 | 14,703,641,774 | 28,308 | (+60, -60) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRLLRLLRRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRLLRLLRRRRR.lean) proves continuation given the entrance at move 14,703,641,774. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLLRLLRRRRR/highway`, `LRLLLRLLRLLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLLRLLRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLLLRLLRLLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLLRLLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLLRLLRRRRR 28308 60 -60 14703641774
```
<!-- /claim-evidence -->
