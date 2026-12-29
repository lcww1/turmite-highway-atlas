# LLRLRLLRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7c8c68e0f4cba88999d5.html#t-809bf64fb2906153e2ca) · [Twenty twelve-letter highways](../../data/radeon-twelve/README.md)

![Twelve repeats of LLRLRLLRRLRR and one period](../../images/LLRLRLLRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 482,512,727 | 482,512,728 | 482,512,731 | 392 | (-2, -2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [twelve-letter Radeon search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-twelve/README.md) found this highway after the previous 200-million-move observation. Historical priority has not been assessed.

**Drawing** · Added to index · **Traversal** · Added to index. The comparison uses the 4,839 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRRLRR.lean) proves continuation given the entrance at move 482,512,731. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-twelve/entries.csv) · [Axioms](../../data/radeon-twelve/axioms.txt) · [Rebuild](../../data/radeon-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLRR/highway`, `LLRLRLLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLRR 392 -2 -2 482512731
```
<!-- /claim-evidence -->
