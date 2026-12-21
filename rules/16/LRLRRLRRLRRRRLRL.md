# LRLRRLRRLRRRRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRLRRRRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4615c315adcd325a6d67.html#t-3ce8cea6d8c4eabf19bd) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLRRLRRRRLRL and one period](../../images/LRLRRLRRLRRRRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,838,732,739 | 2,838,732,740 | 2,838,732,740 | 3,678 | (+5, +15) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLRRLRRRRLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRRLRRRRLRL.lean) proves continuation given the entrance at move 2,838,732,740. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRLRRRRLRL/highway`, `LRLRRLRRLRRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRLRRRRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRLRRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRLRRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRLRRRRLRL 3678 5 15 2838732740
```
<!-- /claim-evidence -->
