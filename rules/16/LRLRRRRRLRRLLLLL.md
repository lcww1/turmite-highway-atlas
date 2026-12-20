# LRLRRRRRLRRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRRLRRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/08ff0e16f960461c2746.html#t-516614a0d4ca7f9c9e6a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRRRLRRLLLLL and one period](../../images/LRLRRRRRLRRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 181,738,688 | 181,738,689 | 181,738,728 | 284 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRRRLRRLLLLL.lean) proves continuation given the entrance at move 181,738,728. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRRLRRLLLLL/highway`, `LRLRRRRRLRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRRLRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRRLRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRRLRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRRLRRLLLLL 284 2 2 181738728
```
<!-- /claim-evidence -->
