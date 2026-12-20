# LLLLLRLRLLLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLRLLLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/a4f247deee76e60d0f99.html#t-63a296e228519de4e689) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLRLRLLLRLLLR and one period](../../images/LLLLLRLRLLLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 701,978,028 | 701,978,029 | 701,978,201 | 170 | (+1, +1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLRLRLLLRLLLR.lean) proves continuation given the entrance at move 701,978,201. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLRLLLRLLLR/highway`, `LLLLLRLRLLLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLRLLLRLLLR` in the evidence tables.

`python3 tools/evidence.py LLLLLRLRLLLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLRLLLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLRLLLRLLLR 170 1 1 701978201
```
<!-- /claim-evidence -->
