# LLLRRRLLRLLLLRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRLLLLRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb143fc3a7083f86ae94.html#t-898530034c78dc6bd1a8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLLRLLLLRRR and one period](../../images/LLLRRRLLRLLLLRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,399,082,909 | 2,399,082,910 | 2,399,082,915 | 576 | (+4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLLRLLLLRRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLLRLLLLRRR.lean) proves continuation given the entrance at move 2,399,082,915. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRLLLLRRR/highway`, `LLLRRRLLRLLLLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRLLLLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRLLLLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRLLLLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRLLLLRRR 576 4 4 2399082915
```
<!-- /claim-evidence -->
