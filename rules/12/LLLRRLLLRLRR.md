# LLLRRLLLRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLLLRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fa8e8361f250cd8211bf.html#t-6ba1a71880eab3557d48) · [21 highways beyond one billion moves](../../data/radeon-ten/README.md)

![Twelve repeats of LLLRRLLLRLRR and one period](../../images/LLLRRLLLRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,561,882,433 | 6,561,882,434 | 6,561,882,434 | 740 | (+4, +4) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [ten-billion-move search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-ten/README.md) found this highway after the previous one-billion observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,859 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLLLRLRR.lean) proves continuation given the entrance at move 6,561,882,434. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-ten/entries.csv) · [Axioms](../../data/radeon-ten/axioms.txt) · [Rebuild](../../data/radeon-ten/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLLLRLRR/highway`, `LLLRRLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLRRLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLLLRLRR 740 4 4 6561882434
```
<!-- /claim-evidence -->
