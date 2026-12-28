# LLLLRRRRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fb972318316063426480.html#t-528fd86e8b6b150bb7cd) · [Seven late highways](../../data/late-twelve/README.md)

![Twelve repeats of LLLLRRRRLRLL and one period](../../images/LLLLRRRRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 141,071,002 | 141,071,003 | 141,071,014 | 268 | (+2, -2) |

The head starts at the origin facing north on a blank lattice. Pose includes incoming heading. The full event includes the colour read before turning.

Previously reported by [rayhandestian/slow-ants · RRRRLLLLRLRR · B line 1942](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/data/B.jsonl#L1942). Reflect every turn to obtain this word without changing phase.

**Drawing** · In earlier index · **Traversal** · Added to index. The comparison uses the 4,832 illustrated rules immediately before this update.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRRLRLL.lean) proves continuation given the entrance at move 141,071,014. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance from blank. Both numerical walks check the clocks and least period.

[Entrance checks](../../data/late-twelve/entries.csv) · [Axioms](../../data/late-twelve/axioms.txt) · [Rebuild](../../data/late-twelve/README.md#verification)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRLRLL/highway`, `LLLLRRRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRLRLL 268 2 -2 141071014
```
<!-- /claim-evidence -->
