# LLRRLLRRLRLLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRLRLLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/13e9d99d981742f77519.html#t-e401ce7a012ef5fbf152) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLRRLRLLLLRL and one period](../../images/LLRRLLRRLRLLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,234,787,257 | 2,234,787,258 | 2,234,787,258 | 366 | (-3, +3) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLRRLRLLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLRRLRLLLLRL.lean) proves continuation given the entrance at move 2,234,787,258. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRLRLLLLRL/highway`, `LLRRLLRRLRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRLRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRLRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRLRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRLRLLLLRL 366 -3 3 2234787258
```
<!-- /claim-evidence -->
