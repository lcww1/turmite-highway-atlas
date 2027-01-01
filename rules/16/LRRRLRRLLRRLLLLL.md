# LRRRLRRLLRRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLRRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f2295eb2e11e87a1b22b.html#t-fe3f824d2d539528ec3e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRRRLRRLLRRLLLLL and one period](../../images/LRRRLRRLLRRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 46,713,277,344 | 46,713,277,345 | 46,713,277,345 | 564 | (+4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRRRLRRLLRRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRRRLRRLLRRLLLLL.lean) proves continuation given the entrance at move 46,713,277,345. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLRRLLLLL/highway`, `LRRRLRRLLRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLRRLLLLL 564 4 -4 46713277345
```
<!-- /claim-evidence -->
