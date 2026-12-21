# LLLRRLRRRLLLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRRRLLLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-946ee3fa28d013e6f19c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRRRLLLLRRL and one period](../../images/LLLRRLRRRLLLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,331,005,561 | 1,331,005,562 | 1,331,005,721 | 380 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRLRRRLLLLRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRRRLLLLRRL.lean) proves continuation given the entrance at move 1,331,005,721. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRRRLLLLRRL/highway`, `LLLRRLRRRLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRRRLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRRRLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRRRLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRRRLLLLRRL 380 2 2 1331005721
```
<!-- /claim-evidence -->
