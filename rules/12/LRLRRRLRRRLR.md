# LRLRRRLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/48104f950bd79f82ad15.html#t-33f76e1fce703d122d7d) · [21 highways beyond one billion moves](../../data/radeon-ten/README.md)

![Twelve repeats of LRLRRRLRRRLR and one period](../../images/LRLRRRLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,629,133,948 | 3,629,133,949 | 3,629,133,990 | 338 | (-1, -3) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [ten-billion-move search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-ten/README.md) found this highway after the previous one-billion observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 4,859 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLRRRLR.lean) proves continuation given the entrance at move 3,629,133,990. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-ten/entries.csv) · [Axioms](../../data/radeon-ten/axioms.txt) · [Rebuild](../../data/radeon-ten/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRRLR/highway`, `LRLRRRLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRRLR 338 -1 -3 3629133990
```
<!-- /claim-evidence -->
