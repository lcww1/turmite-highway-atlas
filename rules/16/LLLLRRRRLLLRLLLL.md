# LLLLRRRRLLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRRRRLLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/3f5a5219d86d703e2752.html#t-6cb3c30d27e93253e5a9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRRRRLLLRLLLL and one period](../../images/LLLLRRRRLLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 23,184,724,408 | 23,184,724,409 | 23,184,724,412 | 228 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRRRRLLLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRRRRLLLRLLLL.lean) proves continuation given the entrance at move 23,184,724,412. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRRRRLLLRLLLL/highway`, `LLLLRRRRLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRRRRLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLLRRRRLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRRRRLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRRRRLLLRLLLL 228 2 -2 23184724412
```
<!-- /claim-evidence -->
