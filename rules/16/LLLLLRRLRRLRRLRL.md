# LLLLLRRLRRLRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLRRLRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-1acb2db1adf263066d80) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRLRRLRRLRL and one period](../../images/LLLLLRRLRRLRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 31,499,008,086 | 31,499,008,087 | 31,499,008,369 | 504 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLRRLRRLRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRLRRLRRLRL.lean) proves continuation given the entrance at move 31,499,008,369. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLRRLRRLRL/highway`, `LLLLLRRLRRLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLRRLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLRRLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLRRLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLRRLRRLRL 504 2 2 31499008369
```
<!-- /claim-evidence -->
