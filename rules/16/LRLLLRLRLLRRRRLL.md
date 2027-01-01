# LRLLLRLRLLRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLRLLRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/36aa3e84d371f3a2027f.html#t-9de6dbded943b4a5836f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRLRLLRRRRLL and one period](../../images/LRLLLRLRLLRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 53,957,102,446 | 53,957,102,447 | 53,957,102,447 | 1,664 | (+8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRLRLLRRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRLRLLRRRRLL.lean) proves continuation given the entrance at move 53,957,102,447. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLRLLRRRRLL/highway`, `LRLLLRLRLLRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLRLLRRRRLL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLRLLRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLRLLRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLRLLRRRRLL 1664 8 -8 53957102447
```
<!-- /claim-evidence -->
