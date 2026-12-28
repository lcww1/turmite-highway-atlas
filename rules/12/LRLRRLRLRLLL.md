# LRLRRLRLRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5e1f344ac31b3d2ee855.html#t-3082604a369625b515f4) · [Seven late highways](../../data/late-twelve/README.md)

![Twelve repeats of LRLRRLRLRLLL and one period](../../images/LRLRRLRLRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 123,245,413 | 123,245,414 | 123,245,623 | 500 | (-4, -4) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

Previously reported by [rayhandestian/slow-ants · RLRLLRLRLRRR · B line 2940](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/data/B.jsonl#L2940). Reflect every turn to obtain this word without changing phase.

**Drawing** · Added to index · **Traversal** · Added to index. The comparison uses the 4,832 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLRLRLLL.lean) proves continuation given the entrance at move 123,245,623. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/late-twelve/entries.csv) · [Axioms](../../data/late-twelve/axioms.txt) · [Rebuild](../../data/late-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRLLL/highway`, `LRLRRLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRLLL 500 -4 -4 123245623
```
<!-- /claim-evidence -->
