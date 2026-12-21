# LRLLRLRRLLLRRLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLLLRRLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/1c7a26eba4181f779ec8.html#t-23a75b05f8043b1d6e3b) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLLLRRLLL and one period](../../images/LRLLRLRRLLLRRLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,840,367,837 | 6,840,367,838 | 6,840,367,863 | 2,388 | (+6, -6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRRLLLRRLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLLLRRLLL.lean) proves continuation given the entrance at move 6,840,367,863. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLLLRRLLL/highway`, `LRLLRLRRLLLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLLLRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLLLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLLLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLLLRRLLL 2388 6 -6 6840367863
```
<!-- /claim-evidence -->
