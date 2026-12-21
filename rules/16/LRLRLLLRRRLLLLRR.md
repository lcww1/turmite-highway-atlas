# LRLRLLLRRRLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRRRLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e898fa4ce6ada4aa1a2a.html#t-e910edbea2f4e718b791) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLLLRRRLLLLRR and one period](../../images/LRLRLLLRRRLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,387,707,957 | 4,387,707,958 | 4,387,707,970 | 856 | (+2, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLLLRRRLLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLLRRRLLLLRR.lean) proves continuation given the entrance at move 4,387,707,970. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRRRLLLLRR/highway`, `LRLRLLLRRRLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRRRLLLLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRRRLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRRRLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRRRLLLLRR 856 2 -6 4387707970
```
<!-- /claim-evidence -->
