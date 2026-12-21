# LLRRRLLLLRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c97ac43d066c67d34cdd.html#t-af695b27ab4d0e7296b9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLLLRLRLLRR and one period](../../images/LLRRRLLLLRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,797,547,641 | 1,797,547,642 | 1,797,547,645 | 2,968 | (+12, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLLLRLRLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLLLRLRLLRR.lean) proves continuation given the entrance at move 1,797,547,645. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLRLRLLRR/highway`, `LLRRRLLLLRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLRLRLLRR 2968 12 -12 1797547645
```
<!-- /claim-evidence -->
