# LRLLRRLLLRLLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRLLLRLLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/66982ef3d9819fcbbc79.html#t-44f0a7e97593624e8055) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRRLLLRLLRRRR and one period](../../images/LRLLRRLLLRLLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 9,390,079,857 | 9,390,079,858 | 9,390,079,860 | 408 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRRLLLRLLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRRLLLRLLRRRR.lean) proves continuation given the entrance at move 9,390,079,860. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRLLLRLLRRRR/highway`, `LRLLRRLLLRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRLLLRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLLRRLLLRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRLLLRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRLLLRLLRRRR 408 -2 -2 9390079860
```
<!-- /claim-evidence -->
