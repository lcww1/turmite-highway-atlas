# LLRRLRRLRLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRLRLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/64f52fbf39627c25958d.html#t-ecbabf3b56e40b5a1494) · [Twenty twelve-letter highways](../../data/radeon-twelve/README.md)

![Twelve repeats of LLRRLRRLRLRL and one period](../../images/LLRRLRRLRLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 504,911,426 | 504,911,427 | 504,911,427 | 148 | (-2, +0) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [twelve-letter Radeon search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-twelve/README.md) found this highway after the previous 200-million-move observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 4,839 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLRRLRLRL.lean) proves continuation given the entrance at move 504,911,427. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-twelve/entries.csv) · [Axioms](../../data/radeon-twelve/axioms.txt) · [Rebuild](../../data/radeon-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRLRLRL/highway`, `LLRRLRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRLRLRL 148 -2 0 504911427
```
<!-- /claim-evidence -->
