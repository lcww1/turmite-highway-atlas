# LLLRRRLLRLLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRLLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1d851dbffa944d32df0e.html#t-c8376671bfd47fda92e6) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLLRLLLLLLR and one period](../../images/LLLRRRLLRLLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,474,651,286 | 4,474,651,287 | 4,474,651,287 | 612 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLLRLLLLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLLRLLLLLLR.lean) proves continuation given the entrance at move 4,474,651,287. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRLLLLLLR/highway`, `LLLRRRLLRLLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRLLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRLLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRLLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRLLLLLLR 612 -4 -4 4474651287
```
<!-- /claim-evidence -->
