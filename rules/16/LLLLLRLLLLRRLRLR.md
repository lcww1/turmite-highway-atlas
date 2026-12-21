# LLLLLRLLLLRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLLRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/504c147b42e021eb2288.html#t-0fc8d93cfc07d60f0cad) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLLLLRRLRLR and one period](../../images/LLLLLRLLLLRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,594,675,785 | 5,594,675,786 | 5,594,675,786 | 472 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRLLLLRRLRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLLLLRRLRLR.lean) proves continuation given the entrance at move 5,594,675,786. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLLRRLRLR/highway`, `LLLLLRLLLLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLLRRLRLR 472 -2 2 5594675786
```
<!-- /claim-evidence -->
