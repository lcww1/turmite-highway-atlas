# LLLLLRRRLLLRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRRLLLRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-0cdb28fe4fc86db56031) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRRRLLLRRRRR and one period](../../images/LLLLLRRRLLLRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 659,890,042 | 659,890,043 | 659,890,044 | 344 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRRRLLLRRRRR.lean) proves continuation given the entrance at move 659,890,044. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRRLLLRRRRR/highway`, `LLLLLRRRLLLRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRRLLLRRRRR` in the evidence tables.

`python3 tools/evidence.py LLLLLRRRLLLRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRRLLLRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRRLLLRRRRR 344 2 -2 659890044
```
<!-- /claim-evidence -->
