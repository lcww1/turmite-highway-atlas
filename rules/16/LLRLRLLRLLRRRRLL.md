# LLRLRLLRLLRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRLLRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f164ac7e302652f38528.html#t-9972b3c660ccfc69d291) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRLRLLRLLRRRRLL and one period](../../images/LLRLRLLRLLRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 68,789,258,826 | 68,789,258,827 | 68,789,258,828 | 324 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRLLRLLRRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRLRLLRLLRRRRLL.lean) proves continuation given the entrance at move 68,789,258,828. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRLLRRRRLL/highway`, `LLRLRLLRLLRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRLLRRRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRLLRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRLLRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRLLRRRRLL 324 -2 -2 68789258828
```
<!-- /claim-evidence -->
