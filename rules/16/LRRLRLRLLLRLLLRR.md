# LRRLRLRLLLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRLLLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/da7a1d908891ee3e4d30.html#t-d40a9ac3cfc601535c64) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRLLLRLLLRR and one period](../../images/LRRLRLRLLLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 60,419,088,821 | 60,419,088,822 | 60,419,088,822 | 280 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRLLLRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRLLLRLLLRR.lean) proves continuation given the entrance at move 60,419,088,822. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRLLLRLLLRR/highway`, `LRRLRLRLLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRLLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRLLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRLLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRLLLRLLLRR 280 -2 2 60419088822
```
<!-- /claim-evidence -->
