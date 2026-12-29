# LRLRLLRRLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLRRLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/466688fd4734e341f263.html#t-68911c94b071f80c38bb) · [Twenty twelve-letter highways](../../data/radeon-twelve/README.md)

![Twelve repeats of LRLRLLRRLRRL and one period](../../images/LRLRLLRRLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 823,350,863 | 823,350,864 | 823,350,864 | 228 | (-2, -2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [twelve-letter Radeon search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-twelve/README.md) found this highway after the previous 200-million-move observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 4,839 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLLRRLRRL.lean) proves continuation given the entrance at move 823,350,864. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-twelve/entries.csv) · [Axioms](../../data/radeon-twelve/axioms.txt) · [Rebuild](../../data/radeon-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLRRLRRL/highway`, `LRLRLLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLRRLRRL 228 -2 -2 823350864
```
<!-- /claim-evidence -->
