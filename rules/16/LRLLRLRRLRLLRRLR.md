# LRLLRLRRLRLLRRLR

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLRLLRRLR) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/9ff9e5b13a73a8cd3c59.html#t-a3434ab90b4a1e6a892a) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLRLLRRLR and one period](../../images/LRLLRLRRLRLLRRLR.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 304,715,081 | 304,715,082 | 304,715,291 | 212 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLRLLRRLR.lean) proves continuation given the entrance at move 304,715,291. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLRLLRRLR/highway`, `LRLLRLRRLRLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLRLLRRLR` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLRLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLRLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLRLLRRLR 212 -2 -2 304715291
```
<!-- /claim-evidence -->
