# LRLLLRLLRRRRRRLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLLRLLRRRRRRLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/e6cf9471ce172a23439c.html#t-e38f529275ded2e9ed9b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLLRLLRRRRRRLL and one period](../../images/LRLLLRLLRRRRRRLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 3,147,094,628 | 3,147,094,629 | 3,147,094,630 | 4,208 | (-12, -12) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLLRLLRRRRRRLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLLRLLRRRRRRLL.lean) proves continuation given the entrance at move 3,147,094,630. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLLRLLRRRRRRLL/highway`, `LRLLLRLLRRRRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLLRLLRRRRRRLL` in the evidence tables.

`python3 tools/evidence.py LRLLLRLLRRRRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLLRLLRRRRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLLRLLRRRRRRLL 4208 -12 -12 3147094630
```
<!-- /claim-evidence -->
