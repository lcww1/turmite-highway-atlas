# LRLRLRLLRLRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRLRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/0927027308953a25c0ab.html#t-ad5353371f333c4cff61) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLRLRLLRLRLRRLL and one period](../../images/LRLRLRLLRLRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 38,339,336,207 | 38,339,336,208 | 38,339,336,208 | 1,732 | (-8, -8) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLRLRLLRLRLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLRLRLLRLRLRRLL.lean) proves continuation given the entrance at move 38,339,336,208. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRLRLRRLL/highway`, `LRLRLRLLRLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRLRLRRLL 1732 -8 -8 38339336208
```
<!-- /claim-evidence -->
