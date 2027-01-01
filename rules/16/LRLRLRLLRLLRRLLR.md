# LRLRLRLLRLLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRLLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3e8fedd355a31a977457.html#t-61d4b09217f65b52c24a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRLLRRLLR and one period](../../images/LRLRLRLLRLLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 47,144,853,108 | 47,144,853,109 | 47,144,853,109 | 662 | (-5, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLLRLLRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRLLRRLLR.lean) proves continuation given the entrance at move 47,144,853,109. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRLLRRLLR/highway`, `LRLRLRLLRLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRLLRRLLR 662 -5 3 47144853109
```
<!-- /claim-evidence -->
