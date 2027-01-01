# LRLRLRLLRRRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRRRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cf67ae8534e2af0c356c.html#t-1228c0a6f7fb98e33a12) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRRRLRLLR and one period](../../images/LRLRLRLLRRRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 45,439,461,093 | 45,439,461,094 | 45,439,461,095 | 240 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLLRRRLRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRRRLRLLR.lean) proves continuation given the entrance at move 45,439,461,095. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRRRLRLLR/highway`, `LRLRLRLLRRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRRRLRLLR 240 2 -2 45439461095
```
<!-- /claim-evidence -->
