# LLRRRLLRLLRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/f66024952709c7b1e34e.html#t-a300eec42d3286d05302) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLRRRLLRLLRLLLLL and one period](../../images/LLRRRLLRLLRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 4,043,160,517 | 4,043,160,518 | 4,043,160,524 | 848 | (-4, +4) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · Frontier addition · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRRRLLRLLRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLRRRLLRLLRLLLLL.lean) proves continuation given the entrance at move 4,043,160,524. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLRLLLLL/highway`, `LLRRRLLRLLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLRLLLLL 848 -4 4 4043160524
```
<!-- /claim-evidence -->
