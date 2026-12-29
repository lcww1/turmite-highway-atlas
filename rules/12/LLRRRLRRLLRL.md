# LLRRRLRRLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c67bde5dc58c17c3e3fa.html#t-5ba60ca140d100ffa387) · [21 highways beyond one billion moves](../../data/radeon-ten/README.md)

![Twelve repeats of LLRRRLRRLLRL and one period](../../images/LLRRRLRRLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,631,180,405 | 4,631,180,406 | 4,631,180,674 | 284 | (+2, -2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [ten-billion-move search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-ten/README.md) found this highway after the previous one-billion observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,859 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLRRLLRL.lean) proves continuation given the entrance at move 4,631,180,674. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-ten/entries.csv) · [Axioms](../../data/radeon-ten/axioms.txt) · [Rebuild](../../data/radeon-ten/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLRL/highway`, `LLRRRLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLRL 284 2 -2 4631180674
```
<!-- /claim-evidence -->
