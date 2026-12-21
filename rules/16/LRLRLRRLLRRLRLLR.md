# LRLRLRRLLRRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2e02111e6840cc593819.html#t-d0bd0439f29536d50136) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLLRRLRLLR and one period](../../images/LRLRLRRLLRRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,725,857,126 | 1,725,857,127 | 1,725,857,127 | 1,068 | (+8, +0) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRRLLRRLRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLLRRLRLLR.lean) proves continuation given the entrance at move 1,725,857,127. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRRLRLLR/highway`, `LRLRLRRLLRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRRLRLLR 1068 8 0 1725857127
```
<!-- /claim-evidence -->
