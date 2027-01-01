# LRLRRRLLLRLRLLLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLLLRLRLLLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-4a5bee4e7c902c3d189c) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRRLLLRLRLLLR and one period](../../images/LRLRRRLLLRLRLLLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 77,956,551,510 | 77,956,551,511 | 77,956,551,512 | 232 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRRLLLRLRLLLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRRLLLRLRLLLR.lean) proves continuation given the entrance at move 77,956,551,512. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLLLRLRLLLR/highway`, `LRLRRRLLLRLRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLLLRLRLLLR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLLLRLRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLLLRLRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLLLRLRLLLR 232 -2 -2 77956551512
```
<!-- /claim-evidence -->
