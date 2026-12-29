# LLRLLLRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eaf84c418174dda3c9f9.html#t-f3b014402dffa71f4633) · [Twenty twelve-letter highways](../../data/radeon-twelve/README.md)

![Twelve repeats of LLRLLLRRRLRR and one period](../../images/LLRLLLRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 542,415,320 | 542,415,321 | 542,415,322 | 212 | (+2, -2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [twelve-letter Radeon search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-twelve/README.md) found this highway after the previous 200-million-move observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 4,839 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRRRLRR.lean) proves continuation given the entrance at move 542,415,322. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-twelve/entries.csv) · [Axioms](../../data/radeon-twelve/axioms.txt) · [Rebuild](../../data/radeon-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRRLRR/highway`, `LLRLLLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRRLRR 212 2 -2 542415322
```
<!-- /claim-evidence -->
