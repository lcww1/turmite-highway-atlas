# LRLRRLLLRRRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLLRRRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/fc7ba167d7607570feb3.html#t-af166d8ef42794e8fc4e) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLLLRRRRRLRR and one period](../../images/LRLRRLLLRRRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 80,622,505,008 | 80,622,505,009 | 80,622,505,304 | 340 | (+2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLLLRRRRRLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLLLRRRRRLRR.lean) proves continuation given the entrance at move 80,622,505,304. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLLRRRRRLRR/highway`, `LRLRRLLLRRRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLLRRRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRLLLRRRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLLRRRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLLRRRRRLRR 340 2 2 80622505304
```
<!-- /claim-evidence -->
