# LLLLRLRLRLLRRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLRLRLLRRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/91bc7006e78512e53b53.html#t-6eef29ce619fca2bc0ad) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLRLRLRLLRRRLR and one period](../../images/LLLLRLRLRLLRRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 16,020,997,565 | 16,020,997,566 | 16,020,997,566 | 118 | (+1, -1) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLRLRLRLLRRRLR)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLRLRLRLLRRRLR.lean) proves continuation given the entrance at move 16,020,997,566. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLRLRLLRRRLR/highway`, `LLLLRLRLRLLRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLRLRLLRRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLRLRLLRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLRLRLLRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLRLRLLRRRLR 118 1 -1 16020997566
```
<!-- /claim-evidence -->
