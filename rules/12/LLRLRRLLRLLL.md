# LLRLRRLLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/db6d6eb5c78debbbce59.html#t-cf52bda302adcd390b4a) · [21 highways beyond one billion moves](../../data/radeon-ten/README.md)

![Twelve repeats of LLRLRRLLRLLL and one period](../../images/LLRLRRLLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,988,337,222 | 3,988,337,223 | 3,988,337,223 | 1,692 | (+8, -8) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [ten-billion-move search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-ten/README.md) found this highway after the previous one-billion observation. Historical priority has not been assessed.

**Drawing** · Added to index · **Traversal** · Added to index. The comparison uses the 4,859 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLLRLLL.lean) proves continuation given the entrance at move 3,988,337,223. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-ten/entries.csv) · [Axioms](../../data/radeon-ten/axioms.txt) · [Rebuild](../../data/radeon-ten/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRLLL/highway`, `LLRLRRLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRLLL 1692 8 -8 3988337223
```
<!-- /claim-evidence -->
