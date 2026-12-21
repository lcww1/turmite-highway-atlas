# LLLLLLRLLRRLRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLLRRLRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/363103d3fc79d7a3126d.html#t-da039e7fcc68a1d72deb) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLLLLRLLRRLRRLL and one period](../../images/LLLLLLRLLRRLRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,568,840,730 | 4,568,840,731 | 4,568,840,808 | 332 | (-2, +2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLLLLRLLRRLRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLLLLRLLRRLRRLL.lean) proves continuation given the entrance at move 4,568,840,808. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLLRRLRRLL/highway`, `LLLLLLRLLRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLLRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLLRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLLRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLLRRLRRLL 332 -2 2 4568840808
```
<!-- /claim-evidence -->
