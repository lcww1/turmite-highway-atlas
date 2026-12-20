# LLRLLLRLRLRRLRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLRLRRLRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/197dab0c128432e0f5b5.html#t-5941d98a36bfc0407119) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLLLRLRLRRLRLR and one period](../../images/LLRLLLRLRLRRLRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 410,117,340 | 410,117,341 | 410,117,364 | 512 | (-2, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLLLRLRLRRLRLR.lean) proves continuation given the entrance at move 410,117,364. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLRLRRLRLR/highway`, `LLRLLLRLRLRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLRLRRLRLR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLRLRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLRLRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLRLRRLRLR 512 -2 -4 410117364
```
<!-- /claim-evidence -->
