# LLRRLRRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-f9ea9885e771f84dfcbf) · [21 highways beyond one billion moves](../../data/radeon-ten/README.md)

![Twelve repeats of LLRRLRRLRRRL and one period](../../images/LLRRLRRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 1,640,948,801 | 1,640,948,802 | 1,640,949,341 | 78 | (-1, +1) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [ten-billion-move search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-ten/README.md) found this highway after the previous one-billion observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,859 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLRRRL.lean) proves continuation given the entrance at move 1,640,949,341. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-ten/entries.csv) · [Axioms](../../data/radeon-ten/axioms.txt) · [Rebuild](../../data/radeon-ten/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLRRRL/highway`, `LLRRLRRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLRRRL 78 -1 1 1640949341
```
<!-- /claim-evidence -->
