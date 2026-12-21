# LLRLRLRRLRRLRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLRRLRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2d7945247bc540c67145.html#t-3b223c9cccb56a62bbb0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLRRLRRRR and one period](../../images/LLRLRLRRLRRLRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,019,600,400 | 1,019,600,401 | 1,019,600,402 | 176 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLRRLRRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLRRLRRRR.lean) proves continuation given the entrance at move 1,019,600,402. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLRRLRRRR/highway`, `LLRLRLRRLRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLRRLRRRR 176 2 -2 1019600402
```
<!-- /claim-evidence -->
