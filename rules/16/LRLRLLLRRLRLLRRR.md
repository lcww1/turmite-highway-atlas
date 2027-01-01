# LRLRLLLRRLRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRRLRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2f5f6a72d34e372b2438.html#t-f1ab823c248a92ecf691) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLRRLRLLRRR and one period](../../images/LRLRLLLRRLRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 86,965,588,730 | 86,965,588,731 | 86,965,588,735 | 544 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLRRLRLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLRRLRLLRRR.lean) proves continuation given the entrance at move 86,965,588,735. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRRLRLLRRR/highway`, `LRLRLLLRRLRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRRLRLLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRRLRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRRLRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRRLRLLRRR 544 -4 -4 86965588735
```
<!-- /claim-evidence -->
