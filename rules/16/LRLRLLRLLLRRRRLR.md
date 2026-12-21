# LRLRLLRLLLRRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLRLLLRRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0a086f350f8c38b04a72.html#t-38a52a8d5d4450490023) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLRLLLRRRRLR and one period](../../images/LRLRLLRLLLRRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,689,646,237 | 2,689,646,238 | 2,689,646,238 | 308 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLRLLLRRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLRLLLRRRRLR.lean) proves continuation given the entrance at move 2,689,646,238. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLRLLLRRRRLR/highway`, `LRLRLLRLLLRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLRLLLRRRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRLLRLLLRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLRLLLRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLRLLLRRRRLR 308 2 2 2689646238
```
<!-- /claim-evidence -->
