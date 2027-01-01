# LRRLRLRLRLLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRLRLLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/cbd39bb38ce35e3e7c9f.html#t-5fe9e9c0746c56095aee) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRLRLRLRLLRRLLR and one period](../../images/LRRLRLRLRLLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 67,663,160,020 | 67,663,160,021 | 67,663,160,021 | 228 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRLRLRLRLLRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRLRLRLRLLRRLLR.lean) proves continuation given the entrance at move 67,663,160,021. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRLRLLRRLLR/highway`, `LRRLRLRLRLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRLRLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRLRLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRLRLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRLRLLRRLLR 228 2 2 67663160021
```
<!-- /claim-evidence -->
