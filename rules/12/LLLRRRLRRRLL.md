# LLLRRRLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6c9bb8dab2db9afa5666.html#t-4c8a6e4c0d6db46a7aaf) · [Twenty twelve-letter highways](../../data/radeon-twelve/README.md)

![Twelve repeats of LLLRRRLRRRLL and one period](../../images/LLLRRRLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 281,536,171 | 281,536,172 | 281,536,172 | 520 | (-2, +2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [twelve-letter Radeon search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-twelve/README.md) found this highway after the previous 200-million-move observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,839 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRRRLL.lean) proves continuation given the entrance at move 281,536,172. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-twelve/entries.csv) · [Axioms](../../data/radeon-twelve/axioms.txt) · [Rebuild](../../data/radeon-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRRLL/highway`, `LLLRRRLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRRLL 520 -2 2 281536172
```
<!-- /claim-evidence -->
