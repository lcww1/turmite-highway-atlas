# LLLRRLRLLRRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLRRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7658601a470d8f885299.html#t-d61329189c0e53c74643) · [Seven late highways](../../data/late-twelve/README.md)

![Twelve repeats of LLLRRLRLLRRL and one period](../../images/LLLRRLRLLRRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 171,849,457 | 171,849,458 | 171,849,458 | 482 | (-3, +3) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

Previously reported by [rayhandestian/slow-ants · RRRLLRLRRLLR · B line 2087](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/data/B.jsonl#L2087). Reflect every turn to obtain this word without changing phase.

**Drawing** · Added to index · **Traversal** · Added to index. The comparison uses the 4,832 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLLRRL.lean) proves continuation given the entrance at move 171,849,458. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/late-twelve/entries.csv) · [Axioms](../../data/late-twelve/axioms.txt) · [Rebuild](../../data/late-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLRRL/highway`, `LLLRRLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLRRL 482 -3 3 171849458
```
<!-- /claim-evidence -->
