# LLLRRLRLLRRRLRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLRRRLRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html#t-3f168abcb3e16eb9dfbc) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRLRLLRRRLRLL and one period](../../images/LLLRRLRLLRRRLRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 183,422,390 | 183,422,391 | 183,422,391 | 232 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRLRLLRRRLRLL.lean) proves continuation given the entrance at move 183,422,391. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLRRRLRLL/highway`, `LLLRRLRLLRRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLRRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLRRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLRRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLRRRLRLL 232 2 -2 183422391
```
<!-- /claim-evidence -->
