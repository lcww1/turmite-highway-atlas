# LLLLRRRLLRRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRLLRRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fa8e8361f250cd8211bf.html#t-71a4fc6ff3fa5a54daec) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRLLRRLRLLR and one period](../../images/LLLLRRRLLRRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,760,065,033 | 1,760,065,034 | 1,760,065,035 | 828 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRLLRRLRLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRLLRRLRLLR.lean) proves continuation given the entrance at move 1,760,065,035. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRLLRRLRLLR/highway`, `LLLLRRRLLRRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRLLRRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLLRRRLLRRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRLLRRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRLLRRLRLLR 828 4 4 1760065035
```
<!-- /claim-evidence -->
