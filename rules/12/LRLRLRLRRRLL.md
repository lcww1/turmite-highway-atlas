# LRLRLRLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/74383f101dd5679ec05b.html#t-184d4aba1bb3c0c22c45) · [Twenty twelve-letter highways](../../data/radeon-twelve/README.md)

![Twelve repeats of LRLRLRLRRRLL and one period](../../images/LRLRLRLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 687,152,562 | 687,152,563 | 687,152,568 | 916 | (-6, +6) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [twelve-letter Radeon search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-twelve/README.md) found this highway after the previous 200-million-move observation. Historical priority has not been assessed.

**Drawing** · Added to index · **Traversal** · Added to index. The comparison uses the 4,839 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRRLL.lean) proves continuation given the entrance at move 687,152,568. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-twelve/entries.csv) · [Axioms](../../data/radeon-twelve/axioms.txt) · [Rebuild](../../data/radeon-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRLL/highway`, `LRLRLRLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRLL 916 -6 6 687152568
```
<!-- /claim-evidence -->
