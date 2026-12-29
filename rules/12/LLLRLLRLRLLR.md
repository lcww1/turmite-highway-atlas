# LLLRLLRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6320b83f125f50946457.html#t-4d00809526a445f76f79) · [21 highways beyond one billion moves](../../data/radeon-ten/README.md)

![Twelve repeats of LLLRLLRLRLLR and one period](../../images/LLLRLLRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,013,600,541 | 3,013,600,542 | 3,013,600,542 | 360 | (-2, -2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [ten-billion-move search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-ten/README.md) found this highway after the previous one-billion observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,859 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLRLLR.lean) proves continuation given the entrance at move 3,013,600,542. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-ten/entries.csv) · [Axioms](../../data/radeon-ten/axioms.txt) · [Rebuild](../../data/radeon-ten/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLLR/highway`, `LLLRLLRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLLR 360 -2 -2 3013600542
```
<!-- /claim-evidence -->
