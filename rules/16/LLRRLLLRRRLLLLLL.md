# LLRRLLLRRRLLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLRRRLLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/6320b83f125f50946457.html#t-53213ea3cf91e37766f2) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRLLLRRRLLLLLL and one period](../../images/LLRRLLLRRRLLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,560,032,292 | 4,560,032,293 | 4,560,032,293 | 440 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRLLLRRRLLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRLLLRRRLLLLLL.lean) proves continuation given the entrance at move 4,560,032,293. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLRRRLLLLLL/highway`, `LLRRLLLRRRLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLRRRLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLRRRLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLRRRLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLRRRLLLLLL 440 -2 -2 4560032293
```
<!-- /claim-evidence -->
