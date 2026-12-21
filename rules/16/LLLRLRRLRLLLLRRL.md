# LLLRLRRLRLLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/243ad1701e0c0ea94707.html#t-f64cb8414b74864fd8d1) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLRLLLLRRL and one period](../../images/LLLRLRRLRLLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,428,549,417 | 5,428,549,418 | 5,428,549,418 | 1,192 | (-6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLRRLRLLLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLRLLLLRRL.lean) proves continuation given the entrance at move 5,428,549,418. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLLLLRRL/highway`, `LLLRLRRLRLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLLLLRRL 1192 -6 -6 5428549418
```
<!-- /claim-evidence -->
