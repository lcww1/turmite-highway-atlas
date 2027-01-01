# LLLRLLRLLRLLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/069140b77b7ae6e939f6.html#t-185a76b6f517649a784f) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRLLRLLRLLRRLL and one period](../../images/LLLRLLRLLRLLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 69,073,496,847 | 69,073,496,848 | 69,073,496,860 | 368 | (+2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the pre-release illustrated index. Historical priority remains open.

[100-billion-move search](../../data/frontier/hundred-billion.csv) · [Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRLLRLLRLLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRLLRLLRLLRRLL.lean) proves continuation given the entrance at move 69,073,496,860. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/hundred-billion/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLLRRLL/highway`, `LLLRLLRLLRLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLLRRLL 368 2 -2 69073496860
```
<!-- /claim-evidence -->
