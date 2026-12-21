# LLRRLRRLRLRLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLRLRLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/279a3c41110d3ad31078.html#t-094f8f83ac4853ad9a15) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLRRLRLRLLLLR and one period](../../images/LLRRLRRLRLRLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,812,296,029 | 6,812,296,030 | 6,812,296,031 | 188 | (-2, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLRRLRLRLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLRLRLLLLR.lean) proves continuation given the entrance at move 6,812,296,031. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLRLRLLLLR/highway`, `LLRRLRRLRLRLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLRLRLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLRLRLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLRLRLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLRLRLLLLR 188 -2 0 6812296031
```
<!-- /claim-evidence -->
