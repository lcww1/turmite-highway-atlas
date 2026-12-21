# LLLRRRLRRRRLLLLL

[Open this plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLRRRRLLLLL) · [Drawing and order](https://lcww1.github.io/turmite-highway-atlas/shapes/7e02f819b4088c09764f.html#t-9331e59fd904a1793fa9) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of LLLRRRLRRRRLLLLL and one period](../../images/LLLRRRLRRRRLLLLL.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| 6,544,837,722 | 6,544,837,723 | 6,544,837,734 | 336 | (-2, -2) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · In earlier index · **Traversal** · Frontier addition. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

[Ten-billion-move search](../../data/frontier/ten-billion.csv) · [One-billion-move endpoint](../../data/frontier/endpoints.csv) · [Rule coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLLRRRLRRRRLLLLL)

## Propagation from the measured entrance

The [Lean case](../../data/frontier/lean/Cases/LLLRRRLRRRRLLLLL.lean) proves continuation given the entrance at move 6,544,837,734. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLRRRRLLLLL/highway`, `LLLRRRLRRRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLRRRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLRRRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLRRRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLRRRRLLLLL 336 -2 -2 6544837734
```
<!-- /claim-evidence -->
