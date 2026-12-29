# LRLRLRLRRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/77e625af7b2ebe8dcb56.html#t-5449977765590e9eb399) · [21 highways beyond one billion moves](../../data/radeon-ten/README.md)

![Twelve repeats of LRLRLRLRRLLR and one period](../../images/LRLRLRLRRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,495,185,813 | 4,495,185,814 | 4,495,185,814 | 392 | (-4, -4) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [ten-billion-move search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-ten/README.md) found this highway after the previous one-billion observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 4,859 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRLLR.lean) proves continuation given the entrance at move 4,495,185,814. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-ten/entries.csv) · [Axioms](../../data/radeon-ten/axioms.txt) · [Rebuild](../../data/radeon-ten/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLLR/highway`, `LRLRLRLRRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLLR 392 -4 -4 4495185814
```
<!-- /claim-evidence -->
