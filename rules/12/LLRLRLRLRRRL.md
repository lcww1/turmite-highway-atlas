# LLRLRLRLRRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLRRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/4a5df1c9bc33d259eaef.html#t-d344bb8d02fee9c2dfb3) · [Twenty twelve-letter highways](../../data/radeon-twelve/README.md)

![Twelve repeats of LLRLRLRLRRRL and one period](../../images/LLRLRLRLRRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 531,008,472 | 531,008,473 | 531,008,473 | 240 | (+2, -2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

The [twelve-letter Radeon search](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/radeon-twelve/README.md) found this highway after the previous 200-million-move observation. Historical priority has not been assessed.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,839 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLRRRL.lean) proves continuation given the entrance at move 531,008,473. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/radeon-twelve/entries.csv) · [Axioms](../../data/radeon-twelve/axioms.txt) · [Rebuild](../../data/radeon-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLRRRL/highway`, `LLRLRLRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLRRRL 240 2 -2 531008473
```
<!-- /claim-evidence -->
