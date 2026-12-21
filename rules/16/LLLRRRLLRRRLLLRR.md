# LLLRRRLLRRRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRRRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/241418c5032cab28632e.html#t-2b220826f22270a3ae25) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLLRRRLLLRR and one period](../../images/LLLRRRLLRRRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,518,647,963 | 2,518,647,964 | 2,518,647,966 | 22,096 | (+30, -30) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLLRRRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLLRRRLLLRR.lean) proves continuation given the entrance at move 2,518,647,966. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRRRLLLRR/highway`, `LLLRRRLLRRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRRRLLLRR 22096 30 -30 2518647966
```
<!-- /claim-evidence -->
