# LLLRLLRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/85f244273a86a564b2f4.html#t-b0f4ede2735913f5c8da) · [Seven late highways](../../data/late-twelve/README.md)

![Twelve repeats of LLLRLLRRRLRR and one period](../../images/LLLRLLRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 107,097,549 | 107,097,550 | 107,097,551 | 196 | (-2, +2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

Previously reported by [rayhandestian/slow-ants · RRRLRRLLLRLL · B line 1988](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/data/B.jsonl#L1988). Reflect every turn to obtain this word without changing phase.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 4,832 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRRRLRR.lean) proves continuation given the entrance at move 107,097,551. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/late-twelve/entries.csv) · [Axioms](../../data/late-twelve/axioms.txt) · [Rebuild](../../data/late-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRRLRR/highway`, `LLLRLLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRRLRR 196 -2 2 107097551
```
<!-- /claim-evidence -->
