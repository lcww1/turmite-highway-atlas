# LLLRLLLLLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c1bedf9c8742b7c49d57.html#t-d6fe50016da23f7a1c52) · [Twenty twelve-letter highways](../../data/radeon-twelve/README.md)

![Twelve repeats of LLLRLLLLLRLR and one period](../../images/LLLRLLLLLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 734,196,904 | 734,196,905 | 734,196,905 | 376 | (+2, -2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [twelve-letter Radeon search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-twelve/README.md) found this highway after the previous 200-million-move observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,839 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLLLLRLR.lean) proves continuation given the entrance at move 734,196,905. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-twelve/entries.csv) · [Axioms](../../data/radeon-twelve/axioms.txt) · [Rebuild](../../data/radeon-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLLRLR/highway`, `LLLRLLLLLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLLRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLLRLR 376 2 -2 734196905
```
<!-- /claim-evidence -->
