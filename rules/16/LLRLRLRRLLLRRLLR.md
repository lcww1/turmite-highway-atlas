# LLRLRLRRLLLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/37ae8cc772cc1cf20846.html#t-a9e6c90dca1355802e53) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRRLLLRRLLR and one period](../../images/LLRLRLRRLLLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,180,399,798 | 1,180,399,799 | 1,180,399,799 | 284 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRRLLLRRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRRLLLRRLLR.lean) proves continuation given the entrance at move 1,180,399,799. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLRRLLR/highway`, `LLRLRLRRLLLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLRRLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLRRLLR 284 -2 2 1180399799
```
<!-- /claim-evidence -->
