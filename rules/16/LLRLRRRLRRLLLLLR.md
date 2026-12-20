# LLRLRRRLRRLLLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRRLRRLLLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/eaa88c0ef8676de7463e.html#t-3a723ee5bcce72662f64) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRRRLRRLLLLLR and one period](../../images/LLRLRRRLRRLLLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 180,437,351 | 180,437,352 | 180,437,358 | 784 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRRRLRRLLLLLR.lean) proves continuation given the entrance at move 180,437,358. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRRLRRLLLLLR/highway`, `LLRLRRRLRRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRRLRRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLRRRLRRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRRLRRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRRLRRLLLLLR 784 -4 4 180437358
```
<!-- /claim-evidence -->
