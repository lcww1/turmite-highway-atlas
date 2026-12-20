# LLLRLRRLRLLLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRLRLLLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/d05564536a3efd8512f6.html#t-85ec69e2cbb851471b15) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLRRLRLLLLLRR and one period](../../images/LLLRLRRLRLLLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 419,499,285 | 419,499,286 | 419,499,287 | 2,232 | (-10, +10) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLRRLRLLLLLRR.lean) proves continuation given the entrance at move 419,499,287. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRLRLLLLLRR/highway`, `LLLRLRRLRLLLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRLRLLLLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRLRRLRLLLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRLRLLLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRLRLLLLLRR 2232 -10 10 419499287
```
<!-- /claim-evidence -->
