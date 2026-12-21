# LLLLLLLRRRRLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLRRRRLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0342492f84f4c350fb54.html#t-88a51aed9cf0747b4016) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLLRRRRLLRRR and one period](../../images/LLLLLLLRRRRLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,878,345,860 | 3,878,345,861 | 3,878,346,252 | 1,916 | (-6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLLRRRRLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLLRRRRLLRRR.lean) proves continuation given the entrance at move 3,878,346,252. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLRRRRLLRRR/highway`, `LLLLLLLRRRRLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLRRRRLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLRRRRLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLRRRRLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLRRRRLLRRR 1916 -6 6 3878346252
```
<!-- /claim-evidence -->
