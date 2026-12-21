# LLRRRLRRLLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5240ebe0b9db1485e85e.html#t-2ed91c8dff984d022030) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLRRLLLLRLRR and one period](../../images/LLRRRLRRLLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,089,327,775 | 1,089,327,776 | 1,089,327,776 | 224 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLRRLLLLRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLLLLRLRR.lean) proves continuation given the entrance at move 1,089,327,776. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLLLRLRR/highway`, `LLRRRLRRLLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLLLRLRR 224 2 2 1089327776
```
<!-- /claim-evidence -->
