# LLRLRRLRLLRLLLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRLLLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0d4d01858e0c63023767.html#t-49af7b97e187e8a48c06) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRLRLLRLLLRR and one period](../../images/LLRLRRLRLLRLLLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 659,149,301 | 659,149,302 | 659,149,302 | 272 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRLRLLRLLLRR.lean) proves continuation given the entrance at move 659,149,302. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRLLLRR/highway`, `LLRLRRLRLLRLLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRLLLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRLLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRLLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRLLLRR 272 2 -2 659149302
```
<!-- /claim-evidence -->
