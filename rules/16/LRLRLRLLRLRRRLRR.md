# LRLRLRLLRLRRRLRR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRLRRRLRR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/be91dd1e810bf92b890f.html#t-276238c058188a0c149d) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRLRRRLRR and one period](../../images/LRLRLRLLRLRRRLRR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 127,896,128 | 127,896,129 | 127,896,139 | 420 | (-4, -4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRLRRRLRR.lean) proves continuation given the entrance at move 127,896,139. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRLRRRLRR/highway`, `LRLRLRLLRLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRLRRRLRR 420 -4 -4 127896139
```
<!-- /claim-evidence -->
