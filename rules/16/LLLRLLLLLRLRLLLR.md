# LLLRLLLLLRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLLRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c1bedf9c8742b7c49d57.html#t-29bb667a57cb1743ee0c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLLLLRLRLLLR and one period](../../images/LLLRLLLLLRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,311,964,825 | 1,311,964,826 | 1,311,964,826 | 376 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLLLLRLRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLLRLRLLLR.lean) proves continuation given the entrance at move 1,311,964,826. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLLRLRLLLR/highway`, `LLLRLLLLLRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLLRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLLRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLLRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLLRLRLLLR 376 2 2 1311964826
```
<!-- /claim-evidence -->
