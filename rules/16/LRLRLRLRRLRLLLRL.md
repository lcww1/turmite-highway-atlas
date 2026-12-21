# LRLRLRLRRLRLLLRL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRLLLRL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/2384711591cbaffc10c2.html#t-ea2d2025baae9d865bb7) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLRRLRLLLRL and one period](../../images/LRLRLRLRRLRLLLRL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,959,705,518 | 3,959,705,519 | 3,959,705,521 | 1,132 | (-8, +12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLRRLRLLLRL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLRRLRLLLRL.lean) proves continuation given the entrance at move 3,959,705,521. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRLLLRL/highway`, `LRLRLRLRRLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRLLLRL 1132 -8 12 3959705521
```
<!-- /claim-evidence -->
