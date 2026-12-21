# LRLRRLLRLRLRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLRLRLRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1e0c38e15a7305802f3b.html#t-19a03fe96a1d41b95b75) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRRLLRLRLRRRLL and one period](../../images/LRLRRLLRLRLRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,480,856,150 | 3,480,856,151 | 3,480,856,151 | 260 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRRLLRLRLRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRRLLRLRLRRRLL.lean) proves continuation given the entrance at move 3,480,856,151. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLRLRLRRRLL/highway`, `LRLRRLLRLRLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLRLRLRRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRLLRLRLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLRLRLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLRLRLRRRLL 260 -2 2 3480856151
```
<!-- /claim-evidence -->
