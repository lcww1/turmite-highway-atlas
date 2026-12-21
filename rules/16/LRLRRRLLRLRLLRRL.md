# LRLRRRLLRLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLLRLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/46fd515ecb6ac86f6179.html#t-2751b2bef005e04e953b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLLRLRLLRRL and one period](../../images/LRLRRRLLRLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 5,529,698,524 | 5,529,698,525 | 5,529,698,533 | 584 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLLRLRLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLLRLRLLRRL.lean) proves continuation given the entrance at move 5,529,698,533. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLLRLRLLRRL/highway`, `LRLRRRLLRLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLLRLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRLLRLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLLRLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLLRLRLLRRL 584 -4 4 5529698533
```
<!-- /claim-evidence -->
