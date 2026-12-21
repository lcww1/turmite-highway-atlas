# LRLLRLRRLLLRLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRLRRLLLRLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f3cdbc9f913ce7823487.html#t-1c4d3673ba398a8126d4) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LRLLRLRRLLLRLLLL and one period](../../images/LRLLRLRRLLLRLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 2,738,055,867 | 2,738,055,868 | 2,738,055,874 | 1,152 | (+6, +6) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LRLLRLRRLLLRLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LRLLRLRRLLLRLLLL.lean) proves continuation given the entrance at move 2,738,055,874. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRLRRLLLRLLLL/highway`, `LRLLRLRRLLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRLRRLLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LRLLRLRRLLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRLRRLLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRLRRLLLRLLLL 1152 6 6 2738055874
```
<!-- /claim-evidence -->
