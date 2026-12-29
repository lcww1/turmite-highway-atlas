# LRLLRLLLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLLLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9362c274ab29dbe01a68.html#t-96789b75fbef342c12d1) · [21 highways beyond one billion moves](../../data/radeon-ten/README.md)

![Twelve repeats of LRLLRLLLRLLR and one period](../../images/LRLLRLLLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,812,074,954 | 1,812,074,955 | 1,812,074,955 | 844 | (+8, +0) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [ten-billion-move search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-ten/README.md) found this highway after the previous one-billion observation. Historical priority has not been assessed.

**Drawing** · Added to index · **Traversal** · Added to index. The comparison uses the 4,859 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLLLRLLR.lean) proves continuation given the entrance at move 1,812,074,955. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-ten/entries.csv) · [Axioms](../../data/radeon-ten/axioms.txt) · [Rebuild](../../data/radeon-ten/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLLLRLLR/highway`, `LRLLRLLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLLLRLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRLLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLLLRLLR 844 8 0 1812074955
```
<!-- /claim-evidence -->
