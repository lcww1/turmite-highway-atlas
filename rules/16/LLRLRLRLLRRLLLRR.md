# LLRLRLRLLRRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRLLRRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/c374fc02d002684c55c1.html#t-b6ade842d6dc41993ce8) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLRLLRRLLLRR and one period](../../images/LLRLRLRLLRRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,360,715,548 | 4,360,715,549 | 4,360,715,571 | 264 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLRLLRRLLLRR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLRLLRRLLLRR.lean) proves continuation given the entrance at move 4,360,715,571. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRLLRRLLLRR/highway`, `LLRLRLRLLRRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRLLRRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRLLRRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRLLRRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRLLRRLLLRR 264 2 -2 4360715571
```
<!-- /claim-evidence -->
