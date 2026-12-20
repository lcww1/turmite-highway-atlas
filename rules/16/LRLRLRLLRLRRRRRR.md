# LRLRLRLLRLRRRRRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRLRRRRRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/95888edb6fd850d38431.html#t-07b74662e61c0bb4c6f2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRLRRRRRR and one period](../../images/LRLRLRLLRLRRRRRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 105,618,665 | 105,618,666 | 105,618,673 | 1,888 | (+8, +12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRLRRRRRR.lean) proves continuation given the entrance at move 105,618,673. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRLRRRRRR/highway`, `LRLRLRLLRLRRRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRLRRRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRLRRRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRLRRRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRLRRRRRR 1888 8 12 105618673
```
<!-- /claim-evidence -->
