# LLLLRLLLRRLRLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLRRLRLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/5c70bc5e3ce70b2921db.html#t-9e092012a1f28d1cd3d3) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLLLRRLRLLRR and one period](../../images/LLLLRLLLRRLRLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 609,978,222 | 609,978,223 | 609,978,223 | 24,504 | (-12, +12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLLLRRLRLLRR.lean) proves continuation given the entrance at move 609,978,223. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLRRLRLLRR/highway`, `LLLLRLLLRRLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLRRLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLRRLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLRRLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLRRLRLLRR 24504 -12 12 609978223
```
<!-- /claim-evidence -->
