# LLRRLLLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-a7a29e859ec66e64d04d) · [Twenty twelve-letter highways](../../data/radeon-twelve/README.md)

![Twelve repeats of LLRRLLLRLLRR and one period](../../images/LLRRLLLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 402,435,905 | 402,435,906 | 402,435,910 | 236 | (+2, +2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [twelve-letter Radeon search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-twelve/README.md) found this highway after the previous 200-million-move observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,839 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLRLLRR.lean) proves continuation given the entrance at move 402,435,910. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-twelve/entries.csv) · [Axioms](../../data/radeon-twelve/axioms.txt) · [Rebuild](../../data/radeon-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLRLLRR/highway`, `LLRRLLLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLRRLLLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLRLLRR 236 2 2 402435910
```
<!-- /claim-evidence -->
