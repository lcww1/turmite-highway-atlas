# LRLRLRLRRRRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3973a75348d52af72526.html#t-b87f516ed4e1dcd742da) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRRRLLLRR and one period](../../images/LRLRLRLRRRRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,514,608,022 | 6,514,608,023 | 6,514,608,029 | 228 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRRRRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRRRLLLRR.lean) proves continuation given the entrance at move 6,514,608,029. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRRLLLRR/highway`, `LRLRLRLRRRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRRLLLRR 228 2 -2 6514608029
```
<!-- /claim-evidence -->
