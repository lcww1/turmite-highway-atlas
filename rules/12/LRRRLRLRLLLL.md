# LRRRLRLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/06df54992e352fbd8fa6.html#t-965d676717295dd41142) · [Seven late highways](../../data/late-twelve/README.md)

![Twelve repeats of LRRRLRLRLLLL and one period](../../images/LRRRLRLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 109,658,512 | 109,658,513 | 109,658,514 | 176 | (-2, +2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

Previously reported by [rayhandestian/slow-ants · RLLLRLRLRRRR · B line 3343](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/data/B.jsonl#L3343). Reflect every turn to obtain this word without changing phase.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,832 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRLRLLLL.lean) proves continuation given the entrance at move 109,658,514. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/late-twelve/entries.csv) · [Axioms](../../data/late-twelve/axioms.txt) · [Rebuild](../../data/late-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRLRLLLL/highway`, `LRRRLRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LRRRLRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRLRLLLL 176 -2 2 109658514
```
<!-- /claim-evidence -->
