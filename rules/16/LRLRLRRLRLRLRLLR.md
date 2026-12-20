# LRLRLRRLRLRLRLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLRLRLRLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/703c1e9ae7fac7aa7294.html#t-af8c68873d1927bdeae0) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRRLRLRLRLLR and one period](../../images/LRLRLRRLRLRLRLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 118,497,102 | 118,497,103 | 118,497,103 | 512 | (+6, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · In earlier index. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRRLRLRLRLLR.lean) proves continuation given the entrance at move 118,497,103. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLRLRLRLLR/highway`, `LRLRLRRLRLRLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLRLRLRLLR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLRLRLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLRLRLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLRLRLRLLR 512 6 -2 118497103
```
<!-- /claim-evidence -->
