# LRRRLRRRRLRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRRRLRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c96cedd142e625132c1f.html#t-1579b36c2ca7ee3f06bc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRRRLRRRLRR and one period](../../images/LRRRLRRRRLRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,029,125,376 | 2,029,125,377 | 2,029,125,377 | 592 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRRRLRRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRRRLRRRLRR.lean) proves continuation given the entrance at move 2,029,125,377. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRRRLRRRLRR/highway`, `LRRRLRRRRLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRRRLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRRRLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRRRLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRRRLRRRLRR 592 4 -4 2029125377
```
<!-- /claim-evidence -->
