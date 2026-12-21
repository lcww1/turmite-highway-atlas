# LLRLRRLRLLRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/af416f9adda8b5a664de.html#t-04907653df54a52ae5e6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRLRLLL and one period](../../images/LLRLRRLRLLRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,831,666,482 | 2,831,666,483 | 2,831,666,483 | 576 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRRLRLLRLRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRLRLLL.lean) proves continuation given the entrance at move 2,831,666,483. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRLRLLL/highway`, `LLRLRRLRLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRLRLLL 576 -4 -4 2831666483
```
<!-- /claim-evidence -->
