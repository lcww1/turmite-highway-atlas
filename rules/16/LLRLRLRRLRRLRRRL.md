# LLRLRLRRLRRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLRRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2d7945247bc540c67145.html#t-3b223c9cccb56a62bbb0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLRRLRRRL and one period](../../images/LLRLRLRRLRRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,793,343,836 | 3,793,343,837 | 3,793,343,840 | 176 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLRRLRRRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLRRLRRRL.lean) proves continuation given the entrance at move 3,793,343,840. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLRRLRRRL/highway`, `LLRLRLRRLRRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLRRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLRRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLRRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLRRLRRRL 176 2 -2 3793343840
```
<!-- /claim-evidence -->
